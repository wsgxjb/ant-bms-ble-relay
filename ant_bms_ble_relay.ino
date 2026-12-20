/**
 * ANT BMS 蓝牙中继 / BLE Repeater  (ESP32-S3, NimBLE-Arduino 2.6.0)
 * ---------------------------------------------------------------------------
 * 作用：
 *   手机 <--BLE--> ESP32-S3 <--BLE--> 蚂蚁保护板
 *   ESP32 在手机侧"扮演"一块保护板：
 *     - 广播名与保护板完全一致（默认复制），并携带 0xFFE0 服务 UUID
 *     - GATT 提供 0xFFE0 / 0xFFE1（READ + WRITE + WRITE_NR + NOTIFY）
 *     - 手机写入的字节原样转发给保护板，保护板 notify 的字节原样回传
 *   因此蚂蚁 APP 能正常扫描、连接、读数据、改参数（含配对码等应用层校验）。
 *
 * 不做协议解析，纯字节级透传 —— 这一点很关键：
 *   APP 的所有业务（读实时数据、改保护参数、写配对码）都跑在 7E A1 ... AA 55 帧里，
 *   只要字节流不错、不断、不乱序，APP 侧就与直连保护板无差别。
 *
 * 依赖：NimBLE-Arduino 2.6.0（重要：esp32 core 3.3.x / IDF 5.5 必须用 2.6.0，
 *       2.3.x 会在 esp_bt_controller_init 里崩溃重启，见 README 第 12 节）
 * 开发板：ESP32-S3（ESP32 全系亦可，S3 蓝牙 5.0 更稳）
 * 编译：Arduino IDE 2.x + esp32 core 3.x，Flash 任意，PSRAM 不需要
 */

#include <Arduino.h>
#include <NimBLEDevice.h>
#include <Preferences.h>
#include <freertos/FreeRTOS.h>
#include <freertos/queue.h>

/* ======================= 用户配置区 ======================= */

/** 保护板广播名前缀。蚂蚁板一般是 "ANT-BLE..." 或 "ANT@BLE..." */
#define BMS_NAME_PREFIX   "ANT"

/** 串口日志波特率 */
#define SERIAL_BAUD       115200

/**
 * 空闲多久后释放保护板连接（毫秒）。0 = 永不释放（推荐，最稳）
 * 电池长期停放想省电时改成 60000：手机断开 1 分钟后中继主动断开保护板，
 * 只保留广播（约 5~10mA），手机一连上会立刻重连保护板。
 */
#define IDLE_KEEP_LINK_MS 0

/** 状态指示灯引脚，-1 = 不用 */
#define LED_PIN           -1

/** 打开后会把转发的原始字节打到串口，调试用；正式使用建议 0 */
#define LOG_HEX           0

/**
 * 可选：锁定保护板 MAC，避免扫到别人的蚂蚁板。
 * 定义后优先按 MAC 匹配，忽略名字前缀。
 * 例：#define BMS_MAC "C8:1F:BE:12:34:56"
 */
#define BMS_MAC "0F:D2:AD:96:0D:2F"   /* 用户那块 ANT@BLE24AAUB-D20F */

/**
 * 可选：固定中继广播名。不定义则自动复制保护板广播名（推荐）。
 * 只有当 APP 认不出名字、或你想区分"中继"和"原板"时才需要改。
 */
// #define RELAY_NAME "ANT-BLE24CAUB"

/* ========================================================== */

/* 蚂蚁保护板固定 GATT（见 ROCKBUND/ant-bms-display、esphome-ant-bms） */
static NimBLEUUID UUID_SVC((uint16_t)0xFFE0);
static NimBLEUUID UUID_CHR((uint16_t)0xFFE1);

#define PKT_MAX      260          // 单条 ATT 载荷上限（MTU 247 - 3）
#define QUEUE_DEPTH  12

struct Packet {
    uint16_t len;
    uint8_t  data[PKT_MAX];
};

static QueueHandle_t upQ   = nullptr;   // 手机 -> 保护板
static QueueHandle_t downQ = nullptr;   // 保护板 -> 手机

static NimBLEServer*               pServer = nullptr;
static NimBLECharacteristic*       pChr    = nullptr;
static NimBLEAdvertising*          pAdv    = nullptr;
static NimBLEClient*               pClient = nullptr;
static NimBLERemoteCharacteristic* pRemote = nullptr;

static volatile bool     bmsUp        = false;
static volatile bool     phoneUp      = false;
static volatile bool     phoneSub     = false;
static volatile uint16_t phoneHdl     = BLE_HS_CONN_HANDLE_NONE;
static volatile uint16_t bmsMtu       = 23;
static volatile bool     remoteWriteRsp = true;
static volatile bool     remoteNoRsp    = false;
static std::string       advName;      /* 当前广播用的名字，用于判断是否需要重建广播 */

static bool          scanning      = false;
static bool          connecting    = false;
static bool          hasTarget     = false;
static NimBLEAddress targetAddr{};
static std::string   relayName     = "ANT-BLE-RELAY";
static char          learnedName[32] = {0};   /* 扫描回调里写入，loop 里取用，避免跨任务改 std::string */
static volatile bool namePending   = false;
static uint32_t      lastScanStart = 0;
static uint32_t      lastAttempt   = 0;
static uint32_t      idleSince     = 0;

/* 一轮扫描里的"最优候选"：附近可能有好几块蚂蚁板，按 RSSI 挑最强的 */
static NimBLEAddress bestAddr{};
static char          bestName[32] = {0};
static volatile int  bestRssi     = -127;
static volatile bool bestFound    = false;
static int           candCount    = 0;

/* 现场可改的配置，存 NVS，串口命令修改，不用重新编译 */
static Preferences   prefs;
static char          cfgMac[20]    = {0};        /* 形如 c8:1f:be:11:22:33，空=按信号选 */
static char          cfgPrefix[24] = "ANT";      /* 板名前缀 */
static const char*   CFG_NS = "relay";

static const uint32_t SCAN_MS  = 4000;
static const uint32_t RETRY_MS = 3000;

/* ---------------------- 工具函数 ---------------------- */

static bool macMatchStr(const NimBLEAddress& a, const char* want) {
    std::string s = a.toString();
    std::string t(want);
    for (auto& c : s) c = (char)tolower(c);
    for (auto& c : t) c = (char)tolower(c);
    return !t.empty() && s == t;
}

/* 校验 "xx:xx:xx:xx:xx:xx" 格式，顺手统一成小写 */
static bool normalizeMac(const char* in, char* out, size_t outLen) {
    if (strlen(in) != 17 || outLen < 18) return false;
    for (int i = 0; i < 17; i++) {
        char c = in[i];
        if ((i % 3) == 2) {
            if (c != ':' && c != '-') return false;
            out[i] = ':';
        } else {
            if (!isxdigit((unsigned char)c)) return false;
            out[i] = (char)tolower((unsigned char)c);
        }
    }
    out[17] = 0;
    return true;
}

static bool enqueue(QueueHandle_t q, const uint8_t* d, size_t n) {
    if (q == nullptr || n == 0) return false;
    if (n > PKT_MAX) n = PKT_MAX;
    Packet p;
    p.len = (uint16_t)n;
    memcpy(p.data, d, n);
    return xQueueSend(q, &p, 0) == pdTRUE;
}

static uint16_t chunkOf(uint16_t mtu) {
    if (mtu < 23) mtu = 23;
    uint16_t c = mtu - 3;
    if (c > PKT_MAX) c = PKT_MAX;
    return c;
}

static void logHex(const char* tag, const uint8_t* d, size_t n) {
#if LOG_HEX
    Serial.printf("%s %u:", tag, (unsigned)n);
    for (size_t i = 0; i < n && i < 24; i++) Serial.printf(" %02X", d[i]);
    Serial.println(n > 24 ? " ..." : "");
#else
    (void)tag; (void)d; (void)n;
#endif
}

/* ---------------------- 手机侧（GATT Server） ---------------------- */

class ServerCB : public NimBLEServerCallbacks {
    void onConnect(NimBLEServer* s, NimBLEConnInfo& info) override {
        phoneHdl = info.getConnHandle();
        phoneUp  = true;
        idleSince = 0;
        /* 15~30ms 连接间隔，兼顾响应速度与稳定性 */
        s->updateConnParams(phoneHdl, 12, 24, 0, 400);
        Serial.printf("[PHONE] connected, hdl=%u\n", phoneHdl);
    }

    void onDisconnect(NimBLEServer* s, NimBLEConnInfo& info, int reason) override {
        (void)s; (void)info;
        phoneUp  = false;
        phoneSub = false;
        phoneHdl = BLE_HS_CONN_HANDLE_NONE;
        idleSince = millis();
        Serial.printf("[PHONE] disconnected, reason=%d\n", reason);
    }

    void onMTUChange(uint16_t mtu, NimBLEConnInfo& info) override {
        Serial.printf("[PHONE] MTU=%u hdl=%u\n", mtu, info.getConnHandle());
    }
};

class ChrCB : public NimBLECharacteristicCallbacks {
    void onWrite(NimBLECharacteristic* c, NimBLEConnInfo& info) override {
        (void)info;
        NimBLEAttValue v = c->getValue();
        logHex("[UP]", v.data(), v.size());
        if (!enqueue(upQ, v.data(), v.size())) {
            Serial.println("[UP] queue full, dropped");
        }
    }

    void onSubscribe(NimBLECharacteristic* c, NimBLEConnInfo& info, uint16_t subValue) override {
        (void)c; (void)info;
        phoneSub = (subValue & 0x01) != 0;
        Serial.printf("[PHONE] notify subscription = %u\n", subValue);
    }
};

/* ---------------------- 保护板侧（GATT Client） ---------------------- */

class ClientCB : public NimBLEClientCallbacks {
    void onConnect(NimBLEClient* c) override {
        Serial.printf("[BMS] connected, MTU=%u\n", c->getMTU());
    }

    void onDisconnect(NimBLEClient* c, int reason) override {
        (void)c;
        bmsUp = false;
        pRemote = nullptr;
        lastAttempt = millis();
        Serial.printf("[BMS] disconnected, reason=%d\n", reason);
    }
};

static void bmsNotifyCB(NimBLERemoteCharacteristic*, uint8_t* data, size_t len, bool) {
    logHex("[DN]", data, len);
    if (!enqueue(downQ, data, len)) {
        Serial.println("[DN] queue full, dropped");
    }
}

static NimBLERemoteCharacteristic* findUartChar(NimBLEClient* c) {
    /* 兜底：某些固件服务/特征 UUID 不是 FFE0/FFE1，按属性找"能写能通知"的那个 */
    for (auto* s : c->getServices(true)) {
        for (auto* ch : s->getCharacteristics(true)) {
            bool w = ch->canWrite() || ch->canWriteNoResponse();
            bool n = ch->canNotify() || ch->canIndicate();
            if (w && n) {
                Serial.printf("[BMS] fallback char %s / %s\n",
                              s->getUUID().toString().c_str(),
                              ch->getUUID().toString().c_str());
                return ch;
            }
        }
    }
    return nullptr;
}

/* 身份判定：MAC 对上，或名字前缀设得比 "ANT" 更具体且对上，都算命中。
 * 加名字这一路，是因为有些板广播的是会变的私有地址，只锁 MAC 会一直连不上。 */
static bool lockedMode() {
    return cfgMac[0] || strlen(cfgPrefix) > 3;
}

static bool isTarget(const NimBLEAddress& a, const std::string& n) {
    if (cfgMac[0] && macMatchStr(a, cfgMac)) return true;
    if (strlen(cfgPrefix) > 3 && n.rfind(cfgPrefix, 0) == 0) return true;
    return false;
}

class ScanCB : public NimBLEScanCallbacks {
    void onResult(const NimBLEAdvertisedDevice* dev) override {
        if (hasTarget || bmsUp || connecting) return;
        if (!dev->haveName()) return;

        std::string n = dev->getName();
        int         r = dev->getRSSI();

        if (lockedMode()) {
            /* 锁定了身份：只认这一块，扫到立刻收工 */
            if (isTarget(dev->getAddress(), n)) {
                targetAddr = dev->getAddress();
                hasTarget  = true;
                strncpy(learnedName, n.c_str(), sizeof(learnedName) - 1);
                learnedName[sizeof(learnedName) - 1] = 0;
                namePending = true;
                Serial.printf("[BMS] locked hit %s (%s) %d dBm\n",
                              targetAddr.toString().c_str(), n.c_str(), r);
                NimBLEDevice::getScan()->stop();
            }
            return;
        }

        if (n.rfind(cfgPrefix, 0) != 0) return;

        /* 没锁 MAC：附近可能同时有好几块蚂蚁板，先都列出来，扫满一轮再挑最强 */
        if (candCount < 8) {
            candCount++;
            Serial.printf("[CAND] %s  %-16s %d dBm\n",
                          dev->getAddress().toString().c_str(), n.c_str(), r);
        }

        if (r > bestRssi) {
            bestRssi = r;
            bestAddr = dev->getAddress();
            strncpy(bestName, n.c_str(), sizeof(bestName) - 1);
            bestName[sizeof(bestName) - 1] = 0;
            bestFound = true;
        }
    }

    void onScanEnd(const NimBLEScanResults& r, int reason) override {
        (void)r; (void)reason;
        scanning = false;

        if (lockedMode()) {
            static uint8_t miss = 0;
            if (!hasTarget && (++miss % 3) == 1) {
                Serial.printf("[BMS] locked, but no match yet (mac=%s prefix=%s). "
                              "若一直搜不到，试 setname <完整板名>\n",
                              cfgMac[0] ? cfgMac : "-", cfgPrefix);
            }
            return;
        }
        if (hasTarget || !bestFound) return;

        targetAddr = bestAddr;
        hasTarget  = true;
        strncpy(learnedName, bestName, sizeof(learnedName) - 1);
        learnedName[sizeof(learnedName) - 1] = 0;
        namePending = true;

        Serial.printf("[BMS] picked strongest: %s (%s) %d dBm\n",
                      targetAddr.toString().c_str(), learnedName, bestRssi);
        if (bestRssi < -70) {
            Serial.println("[BMS] warn: strongest is weak, maybe wrong board or too far");
        }
    }
};

/* ---------------------- 实例 ---------------------- */

static ServerCB serverCb;
static ChrCB    chrCb;
static ClientCB clientCb;
static ScanCB   scanCb;

/* ---------------------- 广播 ---------------------- */

static void startAdvertising() {
    NimBLEDevice::setDeviceName(relayName.c_str());

    NimBLEAdvertisementData adv;
    adv.setFlags(0x06);                      /* LE General Discoverable, BR/EDR not supported */
    adv.addServiceUUID(UUID_SVC);            /* 关键：APP 若按服务 UUID 过滤也能扫到 */

    bool nameFits = relayName.length() <= 20;
    if (nameFits) adv.setName(relayName);    /* flags3 + uuid4 + name(2+n) <= 31 */

    NimBLEAdvertisementData rsp;
    rsp.setName(relayName);                  /* 名字长时放扫描响应里 */

    pAdv->setAdvertisementData(adv);
    pAdv->setScanResponseData(rsp);
    pAdv->enableScanResponse(true);
    pAdv->setMinInterval(32);
    pAdv->setMaxInterval(48);
    pAdv->start();
    advName = relayName;
    Serial.printf("[RELAY] advertising as \"%s\"\n", relayName.c_str());
}

/* ---------------------- 保护板连接 ---------------------- */

static bool connectBms(const NimBLEAddress& addr) {
    if (scanning) {
        NimBLEDevice::getScan()->stop();
        delay(30);
    }

    if (pClient == nullptr) {
        pClient = NimBLEDevice::createClient();
        if (pClient == nullptr) return false;
        pClient->setClientCallbacks(&clientCb, false);
        pClient->setConnectionParams(12, 24, 0, 400);
        pClient->setConnectTimeout(5000);
    }

    Serial.printf("[BMS] connecting %s ...\n", addr.toString().c_str());
    if (!pClient->connect(addr, true, false, true)) {
        Serial.printf("[BMS] connect failed, err=%d\n", pClient->getLastError());
        return false;
    }

    bmsMtu = pClient->getMTU();
    Serial.printf("[BMS] MTU=%u\n", bmsMtu);

    NimBLERemoteCharacteristic* ch = nullptr;
    NimBLERemoteService* svc = pClient->getService(UUID_SVC);
    if (svc != nullptr) ch = svc->getCharacteristic(UUID_CHR);
    if (ch == nullptr) ch = findUartChar(pClient);
    if (ch == nullptr) {
        Serial.println("[BMS] no writable/notifiable characteristic, abort");
        pClient->disconnect();
        return false;
    }

    /**
     * 默认优先"带响应写"：245 字节的一帧在 MTU=23 时会被拆成 13 个包，
     * 带响应写自带流控，不会把保护板 UART 缓冲冲爆；只支持无响应写的模块才降级。
     * 运行中若带响应写失败，会自动降级为无响应写（见 uplinkTask）。
     */
    remoteWriteRsp = ch->canWrite();
    remoteNoRsp    = false;

    if (!ch->subscribe(true, bmsNotifyCB)) {
        Serial.println("[BMS] subscribe failed, abort");
        pClient->disconnect();
        return false;
    }

    pRemote = ch;
    bmsUp   = true;

    /* 名字可能刚从保护板学来：只在名字变了且当前没连手机时重建广播 */
    if (!phoneUp && (advName != relayName || !pAdv->isAdvertising())) {
        if (pAdv->isAdvertising()) {
            pAdv->stop();
            delay(20);
        }
        startAdvertising();
    }

    Serial.printf("[BMS] link ready (MTU=%u, %s)\n",
                  bmsMtu,
                  (remoteWriteRsp && !remoteNoRsp) ? "write-with-response" : "write-no-response");
    return true;
}

/* ---------------------- 转发任务 ---------------------- */

static void uplinkTask(void*) {
    Packet p;
    for (;;) {
        if (xQueueReceive(upQ, &p, portMAX_DELAY) != pdTRUE) continue;

        /* 等保护板链路就绪，最多等 1.2s（APP 刚连上就发第一帧时很常见） */
        uint32_t t0 = millis();
        while (!bmsUp && millis() - t0 < 1200) vTaskDelay(pdMS_TO_TICKS(20));
        if (!bmsUp || pRemote == nullptr) {
            Serial.println("[UP] no BMS link, dropped");
            continue;
        }

        uint16_t step = chunkOf(bmsMtu);
        for (size_t off = 0; off < p.len; off += step) {
            size_t n = p.len - off;
            if (n > step) n = step;

            bool withRsp = remoteWriteRsp && !remoteNoRsp;
            if (!pRemote->writeValue(p.data + off, n, withRsp)) {
                if (withRsp) {
                    /* 保护板只支持写无响应：永久降级后重试这一片 */
                    remoteNoRsp = true;
                    Serial.println("[UP] fallback to write-no-response");
                    if (pRemote->writeValue(p.data + off, n, false)) continue;
                }
                Serial.println("[UP] write failed");
                break;
            }
        }
    }
}

static void downlinkTask(void*) {
    Packet p;
    for (;;) {
        if (xQueueReceive(downQ, &p, portMAX_DELAY) != pdTRUE) continue;

        if (!phoneUp || !phoneSub || phoneHdl == BLE_HS_CONN_HANDLE_NONE) continue;
        if (pChr == nullptr) continue;

        /* 让 APP 的 read 也能读到最近一帧 */
        pChr->setValue(p.data, p.len);

        uint16_t mtu = pServer->getPeerMTU(phoneHdl);
        uint16_t step = chunkOf(mtu ? mtu : 23);

        for (size_t off = 0; off < p.len; off += step) {
            size_t n = p.len - off;
            if (n > step) n = step;
            if (!pChr->notify(p.data + off, n, phoneHdl)) {
                /* 通知队列忙，等一拍再发，避免整帧丢失 */
                vTaskDelay(pdMS_TO_TICKS(8));
                pChr->notify(p.data + off, n, phoneHdl);
            }
        }
    }
}

/* ---------------------- 扫描 ---------------------- */

static void startScan() {
    NimBLEScan* s = NimBLEDevice::getScan();

    /* 每轮重新统计候选 */
    bestFound = false;
    bestRssi  = -127;
    candCount = 0;
    bestName[0] = 0;

    s->setScanCallbacks(&scanCb, false);
    s->setActiveScan(true);
    s->setInterval(100);
    s->setWindow(70);
    s->start(SCAN_MS, false, false);
    scanning      = true;
    lastScanStart = millis();
    Serial.println("[SCAN] looking for ANT BMS ...");
}

/* ---------------------- 串口命令 ---------------------- */

static void saveMac(const char* v) {
    prefs.begin(CFG_NS, false);
    prefs.putString("mac", v);
    prefs.end();
}

static void saveName(const char* v) {
    prefs.begin(CFG_NS, false);
    prefs.putString("name", v);
    prefs.end();
}

static void clearCfg() {
    prefs.begin(CFG_NS, false);
    prefs.clear();
    prefs.end();
}

static void handleSerial() {
    static char line[64];
    static uint8_t idx = 0;
    while (Serial.available()) {
        char c = (char)Serial.read();
        if (c == '\r' || c == '\n') {
            line[idx] = 0;
            idx = 0;
            if (line[0] == 0) continue;

            if (!strcmp(line, "i") || !strcmp(line, "I")) {
                Serial.printf("relay name : %s\n", relayName.c_str());
                Serial.printf("lock MAC   : %s\n", cfgMac[0] ? cfgMac : "(none, by RSSI)");
                Serial.printf("name prefix: %s\n", cfgPrefix);
                Serial.printf("BMS target : %s\n", targetAddr.toString().c_str());
                Serial.printf("BMS link   : %s\n", bmsUp ? "connected" : "down");
                Serial.printf("BMS MTU    : %u\n", bmsMtu);
                Serial.printf("phone      : %s\n", phoneUp ? "connected" : "none");
                Serial.printf("free heap  : %u\n", (unsigned)ESP.getFreeHeap());
            } else if (!strncmp(line, "setmac ", 7)) {
                char tmp[20];
                if (normalizeMac(line + 7, tmp, sizeof(tmp))) {
                    saveMac(tmp);
                    Serial.printf("[CFG] MAC locked to %s, rebooting...\n", tmp);
                    delay(300);
                    ESP.restart();
                } else {
                    Serial.println("[CFG] bad MAC, format: setmac C8:1F:BE:11:22:33");
                }
            } else if (!strncmp(line, "setname ", 8)) {
                const char* v = line + 8;
                if (strlen(v) > 0 && strlen(v) < sizeof(cfgPrefix)) {
                    saveName(v);
                    Serial.printf("[CFG] name prefix = %s, rebooting...\n", v);
                    delay(300);
                    ESP.restart();
                } else {
                    Serial.println("[CFG] bad name");
                }
            } else if (!strcmp(line, "clearmac") || !strcmp(line, "reset")) {
                clearCfg();
                Serial.println("[CFG] cleared, rebooting...");
                delay(300);
                ESP.restart();
            } else if (!strcmp(line, "r") || !strcmp(line, "R")) {
                Serial.println("[CMD] rescan");
                if (pClient && pClient->isConnected()) pClient->disconnect();
                hasTarget = false;
                lastScanStart = 0;
            } else {
                Serial.println("cmds: i | setmac <mac> | setname <prefix> | clearmac | r");
            }
        } else if (idx < sizeof(line) - 1) {
            line[idx++] = c;
        }
    }
}

/* ---------------------- 主流程 ---------------------- */

void setup() {
    Serial.begin(SERIAL_BAUD);
    delay(200);
    Serial.println();
    Serial.println("=== ANT BMS BLE Relay ===");

#if LED_PIN >= 0
    pinMode(LED_PIN, OUTPUT);
    digitalWrite(LED_PIN, LOW);
#endif

    upQ   = xQueueCreate(QUEUE_DEPTH, sizeof(Packet));
    downQ = xQueueCreate(QUEUE_DEPTH, sizeof(Packet));

    /* 读现场配置：锁了 MAC 就只认那一块，没锁就按信号选 */
    prefs.begin(CFG_NS, true);
    String m = prefs.getString("mac", "");
    String p = prefs.getString("name", "");
    prefs.end();

    char tmp[20];
    if (m.length() == 17 && normalizeMac(m.c_str(), tmp, sizeof(tmp))) {
        strcpy(cfgMac, tmp);
    }
#ifdef BMS_MAC
    else if (normalizeMac(BMS_MAC, tmp, sizeof(tmp))) {
        strcpy(cfgMac, tmp);
    }
#endif
    if (p.length() > 0 && p.length() < sizeof(cfgPrefix)) {
        strncpy(cfgPrefix, p.c_str(), sizeof(cfgPrefix) - 1);
        cfgPrefix[sizeof(cfgPrefix) - 1] = 0;
    }
    Serial.printf("[CFG] lock=%s prefix=%s\n",
                  cfgMac[0] ? cfgMac : "none(RSSI)", cfgPrefix);

    NimBLEDevice::init(relayName.c_str());
    NimBLEDevice::setMTU(247);            /* 蚂蚁应答帧最大 245B 数据域，MTU 247 刚好 */
    NimBLEDevice::setPower(ESP_PWR_LVL_P9);

    pServer = NimBLEDevice::createServer();
    pServer->setCallbacks(&serverCb, false);

    NimBLEService* svc = pServer->createService(UUID_SVC);
    pChr = svc->createCharacteristic(
        UUID_CHR,
        NIMBLE_PROPERTY::READ | NIMBLE_PROPERTY::WRITE |
        NIMBLE_PROPERTY::WRITE_NR | NIMBLE_PROPERTY::NOTIFY);
    pChr->setCallbacks(&chrCb);
    svc->start();

    pAdv = NimBLEDevice::getAdvertising();
    startAdvertising();

    xTaskCreate(uplinkTask,   "up",   4096, nullptr, 3, nullptr);
    xTaskCreate(downlinkTask, "down", 4096, nullptr, 3, nullptr);

    startScan();
}

void loop() {
    uint32_t now = millis();

    /* 扫描回调里学到的板名，在这里搬到 loop 上下文使用 */
#ifndef RELAY_NAME
    if (namePending) {
        namePending = false;
        std::string n(learnedName);
        if (n.length() && n != relayName) relayName = n;
    }
#else
    namePending = false;
#endif

    /* 扫描看门狗：万一没收到 onScanEnd，别把状态机卡死 */
    if (scanning && now - lastScanStart > SCAN_MS + 3000) {
        NimBLEDevice::getScan()->stop();
        scanning = false;
    }

    if (!bmsUp && !connecting) {
        if (hasTarget && now - lastAttempt > 1500) {
            hasTarget   = false;
            connecting  = true;
            lastAttempt = millis();
            NimBLEAddress addr = targetAddr;
            connectBms(addr);
            connecting  = false;
        } else if (!scanning && !hasTarget && now - lastScanStart > RETRY_MS) {
            startScan();
        }
    }

    if (!phoneUp && pAdv != nullptr && !pAdv->isAdvertising()) {
        startAdvertising();
    }

#if IDLE_KEEP_LINK_MS > 0
    if (!phoneUp && bmsUp && idleSince != 0 && now - idleSince > IDLE_KEEP_LINK_MS) {
        Serial.println("[PWR] idle, releasing BMS link");
        pClient->disconnect();
        idleSince = 0;
    }
#endif

#if LED_PIN >= 0
    digitalWrite(LED_PIN, bmsUp ? HIGH : LOW);
#endif

    handleSerial();
    delay(20);
}