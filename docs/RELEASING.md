# UTP Verify 更新与发布说明

这份文档给维护者和协助更新的 AI 使用。每次把代码推到 GitHub，或发布新版本时，按这里的清单执行。

仓库：https://github.com/yizhongzhang-cyber/UTP  
项目网站：https://yizhongzhang-cyber.github.io/UTP/

当前公开版本以 `VERSION` 文件为准。

---

## 1. 先判断这次是哪一种更新

| 类型 | 什么时候用 | 要做什么 |
|---|---|---|
| 普通推送 | 修 bug、补测试、补文档、补示例，版本号不变 | 提交后 `git push origin master` |
| 版本发布 | 用户可见功能变化，需要新安装包 | 先完成版本清单，再打标签发布 GitHub Release |

没有明确要求发新版本时，只推送 `master`，不要擅自打标签。

---

## 2. 绝对不能上传的内容

推送前必须确认这些文件没有进入提交：

| 文件 / 内容 | 原因 |
|---|---|
| `.utp-config.json` | 含 LLM `api_key` |
| `mcp-config.json` | 含本机绝对路径 |
| `.anthropic-key` | 旧版密钥文件 |
| 任何真实 API key、token、密码 | 例如 `sk-...`、`ghp_...`、`github_pat_...` |
| 机器相关绝对路径 | 例如 `C:\Users\...`、`/home/...` |
| `research/` | 内部研究材料，不公开 |
| `download/` | 本地安装包缓存，不进仓库 |
| `utp-verify/target/` | 本地编译产物 |
| `.utp/`、`ledger.json`、运行时扫描结果 | 本地运行产物 |
| 根目录临时规格，如 `transfer_spec.json`、`spec.json` | 运行生成，不是示例 |

可以上传的模板：

- `.utp-config.example.json`：`api_key` 必须留空
- `mcp-config.example.json`：只保留占位路径

如果密钥已经误提交：立刻停止推送，先从历史中清除，再轮换该密钥。不要只删工作区文件。

---

## 3. 普通推送清单

1. `git status`，确认没有密钥文件、临时规格、`download/` 内容。
2. 需要提交的改动已经提交；不要把无关文件塞进同一次提交。
3. `git fetch origin`，确认本地没有落后远程。
4. `git push origin master`。
5. 打开仓库页，确认最新提交已经出现：  
   https://github.com/yizhongzhang-cyber/UTP
6. 如改了 `docs/`，再打开项目网站确认页面已更新：  
   https://yizhongzhang-cyber.github.io/UTP/

---

## 4. 版本发布清单

发布新版本 `X.Y.Z` 时，下面这些位置必须一起改到同一版本号。漏改 banner 或 `VERSION` 是最常见的问题。

### 4.1 版本号

- [ ] `VERSION`
- [ ] `utp-verify/Cargo.toml` 的 `version`
- [ ] `vscode/utp-verify/package.json` 的 `version`
- [ ] `README.md` 顶部 **Version X.Y.Z**
- [ ] `README.md` 的 Download 链接和安装包文件名
- [ ] `docs/README.md` 的 **版本：X.Y.Z** 和下载链接
- [ ] `docs/index.html` 的 `<title>`、`og:title`、导航版本、首页介绍、页脚版本
- [ ] `docs/assets/banner.png` 右下角版本徽章
- [ ] `.github/workflows/release.yml` 的 What's new 说明

下载链接格式：

```text
https://github.com/yizhongzhang-cyber/UTP/releases/download/vX.Y.Z/utp-verify-vX.Y.Z-windows-x64.zip
https://github.com/yizhongzhang-cyber/UTP/releases/download/vX.Y.Z/utp-verify-vX.Y.Z-linux-x64.tar.gz
```

在对应 GitHub Release 真正发布之前，不要把下载链接改到尚不存在的版本。

### 4.2 Banner

文件：`docs/assets/banner.png`  
尺寸：`1600 x 480`

要求：

1. 只改右下角白色圆角徽章里的版本号，例如 `v0.5.1`。
2. 保持原有橙色背景、Logo、标题、副标题和其他徽章不变。
3. 版本号必须与 `VERSION` 一致，前面带 `v`。
4. 改完后打开图片确认：数字清楚、没有裁切、没有残留旧版本号。
5. `README.md` 和 `docs/README.md` 都引用这张图，改一处即可同时生效。

不要重新生成整张 banner，除非维护者明确要求重做视觉设计。

### 4.3 文档与网站

- [ ] `README.md` 增加本版本 What's new
- [ ] `docs/README.md` 增加对应中文更新说明
- [ ] `docs/index.html` 首页介绍与当前版本一致
- [ ] 如有用户可见命令变化，同步 README 命令说明

### 4.4 安装包内容

官方安装包由 GitHub Actions 在打标签后自动构建，不要把本地 `download/*.zip` 提交进仓库。

打包脚本必须包含当前版本需要的工具。至少包括：

- `utp-verify` / `utp-mcp`
- `synth.py`、`run.py`、`setup.ps1`、`setup.sh`
- `examples/`
- `tools/py_translate.py`
- `tools/spec_diff.py`
- `tools/project_scan.py`

如果新增了用户需要的工具脚本，先改 `.github/workflows/release.yml`，再打标签。

### 4.5 发布步骤

1. 完成上面的版本清单，并提交。
2. `git push origin master`
3. 确认 `VERSION` 已是新版本，再打标签：

```bash
git tag -a vX.Y.Z -m "Release vX.Y.Z"
git push origin vX.Y.Z
```

也可以使用：

```bash
bash .github/workflows/tag-release.sh X.Y.Z
```

4. 等待 Actions 里的 `release` 工作流成功：  
   https://github.com/yizhongzhang-cyber/UTP/actions
5. 打开发布页，确认 Windows 和 Linux 安装包都在：  
   https://github.com/yizhongzhang-cyber/UTP/releases
6. 再核对仓库首页 banner、README 版本号、网站版本号是否都是新版本。

---

## 5. 推送前安全检查

在 `git push` 之前执行：

```powershell
git status
git diff --cached
git ls-files | Select-String -Pattern "utp-config.json|mcp-config.json|anthropic-key"
```

并人工确认：

- 暂存区没有 `.utp-config.json`、`mcp-config.json`、`.anthropic-key`
- 示例配置里的 `api_key` 为空
- README / 文档 / 网站里没有真实密钥
- 没有把 `download/`、`research/`、编译产物加进去

---

## 6. 发布后核对

- [ ] https://github.com/yizhongzhang-cyber/UTP 能打开
- [ ] 首页 banner 版本号正确
- [ ] README 显示当前版本
- [ ] 如本次是版本发布，Releases 的 Latest 指向新版本
- [ ] Windows / Linux 安装包文件名与版本号一致
- [ ] https://yizhongzhang-cyber.github.io/UTP/ 能打开，页面版本号正确

如果仓库页暂时打不开，先区分是仓库被设为私有/禁用，还是本地网络访问 GitHub 失败。仓库本身应保持 Public。
