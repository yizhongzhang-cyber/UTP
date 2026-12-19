<p align="center">
  <img src="assets/banner.png" alt="UTP Verify" width="920">
</p>

# UTP Verify 鏂囨。

**鐗堟湰锛?.2.0**

UTP Verify 鏄潰鍚?AI 鐢熸垚浠ｇ爜鐨勫舰寮忓寲楠岃瘉宸ュ叿銆傜粰瀹氬嚱鏁板拰鑷劧璇█闇€姹傦紝瀹冧細璇佹槑浠ｇ爜鏄惁婊¤冻璇ラ渶姹傦紱鑻ヤ笉婊¤冻锛屽垯缁欏嚭鍏蜂綋鍙嶄緥銆?
<p align="center">
  <img src="assets/pipeline.png" alt="楠岃瘉娴佺▼锛氶渶姹傘€佽鏍煎悎鎴愩€乁TP IR銆乑3 涓?Lean 4銆佽瘉鏄庢垨鍙嶄緥" width="920">
</p>

<p align="center">
  <img src="assets/architecture.png" alt="涓夊眰鏋舵瀯锛歀LM 瑙勬牸鍚堟垚銆乁TP IR銆丼MT/Z3 涓?Lean 4" width="920">
</p>

- 椤圭洰缃戠珯锛歨ttps://yizhongzhang-cyber.github.io/UTP/
- 浠撳簱棣栭〉璇存槑锛歔README.md](../README.md)
- 婧愮爜浠撳簱锛歨ttps://github.com/yizhongzhang-cyber/UTP

---

## 瀹夎

鍓嶇疆鏉′欢锛欸it銆丳ython 3.10+銆俁ust 涓?Z3 鐢卞畨瑁呰剼鏈嚜鍔ㄥ鐞嗐€?
### Windows

```powershell
git clone https://github.com/yizhongzhang-cyber/UTP
cd UTP
.\setup.ps1
```

### Linux / macOS

```bash
git clone https://github.com/yizhongzhang-cyber/UTP
cd UTP
bash setup.sh
```

瀹夎瀹屾垚鍚庯紝缂栬緫 `.utp-config.json`锛屽～鍏?LLM 鐨?`api_key`銆傚彲浠?`.utp-config.example.json` 澶嶅埗銆?
---

## 蹇€熷紑濮?
```powershell
# 鍐掔儫娴嬭瘯
.\utp-verify\target\release\utp-verify.exe demo

# 楠岃瘉绀轰緥鍑芥暟
python run.py --file examples\banking.py --func transfer `
  --req "moves amount from fromBalance to toBalance, neither balance goes negative"
```

`examples/` 鐩綍鍖呭惈绀轰緥婧愮爜鍜岃鏍兼枃浠讹紝宸查殢浠撳簱鍙戝竷銆俙download/` 浠呯敤浜庢湰鍦板畨瑁呯紦瀛橈紝涓嶄細涓婁紶銆?
---

## 楠岃瘉鍛戒护

| 鍛戒护 | 鐢ㄩ€?|
|---|---|
| `check` | 妫€鏌?Design 瑙勬牸鐨勫墠缃?鍚庣疆鏉′欢涓庝笉鍙橀噺 |
| `refine` | 妫€鏌ュ疄鐜版槸鍚︾簿鍖栬鏍?|
| `machine` | 鐘舵€佹満 safety / liveness / LTL / 娲婚攣 |
| `concurrent` | 骞跺彂绯荤粺鑱斿悎涓嶅彉閲忋€佹閿併€佹椿閿?|
| `protocol` | 鏈嶅姟鎺ュ彛鍏煎鎬?|
| `complete` | 瑙勬牸瀹屽鎬э紙鍓嶇疆杩囧己 / 鍚庣疆杩囧急锛?|
| `probabilistic` | 姒傜巼涔夊姟 |
| `batch` | 鎵归噺楠岃瘉鐩綍涓殑 JSON 瑙勬牸 |

鏌ョ湅鐗堟湰锛?
```powershell
.\utp-verify\target\release\utp-verify.exe --version
```

---

## 鏀寔鐨勮瑷€

Python銆乀ypeScript / JavaScript銆丟o銆丣ava / Kotlin銆丆#銆丆 / C++銆乂erilog / SystemVerilog銆乂HDL銆丼olidity銆?
---

## 鏂囨。涓庣綉椤?
| 鏂囦欢 | 璇存槑 |
|---|---|
| [README.md](../README.md) | 浠撳簱棣栭〉 Markdown 璇存槑 |
| [index.html](index.html) | 椤圭洰浠嬬粛缃戦〉 |
| [../bench/README.md](../bench/README.md) | 鍩哄噯娴嬭瘯璇存槑 |
| [../LICENSE](../LICENSE) | AGPL-3.0 璁稿彲璇?|
| [../NOTICE](../NOTICE) | 鐗堟潈涓庡弻鍗忚璇存槑 |

---

## 璁稿彲璇?
AGPL-3.0 鍙屽崗璁紙dual license锛夈€傞粯璁ら噰鐢?GNU AGPL-3.0锛圤SI 璁よ瘉鐨勮嚜鐢辫蒋浠跺崗璁級锛氬彲鑷敱浣跨敤銆佸涔犮€佷慨鏀逛笌鍐嶅垎鍙戯紱鑻ュ熀浜庢湰宸ュ叿鏋勫缓浜у搧鎴栫綉缁滄湇鍔★紝闇€鍚屾牱浠?AGPL-3.0 寮€婧愩€傚晢涓氶棴婧愪娇鐢ㄥ彲鍙﹁鍚戜綔鑰?Dr. Yizhong Zhang锛堝紶閫镐腑锛夎喘涔板晢涓氭巿鏉冦€?
