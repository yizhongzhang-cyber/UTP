<p align="center">
  <img src="assets/banner.png" alt="UTP Verify" width="920">
</p>

# UTP Verify 文档

**版本：0.3.0**

UTP Verify 是面向 AI 生成代码的形式化验证工具。给定函数和自然语言需求，它会证明代码是否满足该需求；若不满足，则给出具体反例。

<p align="center">
  <img src="assets/pipeline.png" alt="验证流程：需求、规格合成、UTP IR、Z3 与 Lean 4、证明或反例" width="920">
</p>

<p align="center">
  <img src="assets/architecture.png" alt="三层架构：LLM 规格合成、UTP IR、SMT/Z3 与 Lean 4" width="920">
</p>

- 项目网站：https://yizhongzhang-cyber.github.io/UTP/
- 仓库首页说明：[README.md](../README.md)
- 源码仓库：https://github.com/yizhongzhang-cyber/UTP
- 下载 v0.3.0：[Windows](https://github.com/yizhongzhang-cyber/UTP/releases/download/v0.3.0/utp-verify-v0.3.0-windows-x64.zip) · [Linux](https://github.com/yizhongzhang-cyber/UTP/releases/download/v0.3.0/utp-verify-v0.3.0-linux-x64.tar.gz)
- 参与贡献：[CONTRIBUTING.md](../CONTRIBUTING.md)

---

## 安装

前置条件：Git、Python 3.10+。Rust 与 Z3 由安装脚本自动处理。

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

安装完成后，编辑 `.utp-config.json`，填入 LLM 的 `api_key`。可从 `.utp-config.example.json` 复制。

---

## 快速开始

```powershell
# 冒烟测试
.\utp-verify\target\release\utp-verify.exe demo

# 验证示例函数
python run.py --file examples\banking.py --func transfer `
  --req "moves amount from fromBalance to toBalance, neither balance goes negative"
```

`examples/` 目录包含示例源码和规格文件，已随仓库发布。`download/` 仅用于本地安装缓存，不会上传。

---

## 验证命令

| 命令 | 用途 |
|---|---|
| `check` | 检查 Design 规格的前置/后置条件与不变量 |
| `refine` | 检查实现是否精化规格 |
| `machine` | 状态机 safety / liveness / LTL / 活锁 |
| `concurrent` | 并发系统联合不变量、死锁、活锁 |
| `protocol` | 服务接口兼容性 |
| `complete` | 规格完备性（前置过强 / 后置过弱） |
| `probabilistic` | 概率义务 |
| `batch` | 批量验证目录中的 JSON 规格 |

查看版本：

```powershell
.\utp-verify\target\release\utp-verify.exe --version
```

---

## 支持的语言

Python、TypeScript / JavaScript、Go、Java / Kotlin、C#、C / C++、Verilog / SystemVerilog、VHDL、Solidity。

---

## 文档与网页

| 文件 | 说明 |
|---|---|
| [README.md](../README.md) | 仓库首页 Markdown 说明 |
| [index.html](index.html) | 项目介绍网页 |
| [../bench/README.md](../bench/README.md) | 基准测试说明 |
| [../LICENSE](../LICENSE) | AGPL-3.0 许可证 |
| [../NOTICE](../NOTICE) | 版权与双协议说明 |

---

## 许可证

AGPL-3.0 双协议（dual license）。默认采用 GNU AGPL-3.0（OSI 认证的自由软件协议）：可自由使用、学习、修改与再分发；若基于本工具构建产品或网络服务，需同样以 AGPL-3.0 开源。商业闭源使用可另行向作者 Dr. Yizhong Zhang（张逸中）购买商业授权。
