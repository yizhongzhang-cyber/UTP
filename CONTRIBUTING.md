# Contributing to UTP Verify

感谢关注 UTP Verify。欢迎提交 bug、示例、文档和代码。

## Before you start

1. Read the [README](README.md) and run the demo.
2. Search [existing issues](https://github.com/yizhongzhang-cyber/UTP/issues) before opening a new one.
3. For larger changes, open an issue first so the approach can be discussed.

## Development setup

```powershell
git clone https://github.com/yizhongzhang-cyber/UTP
cd UTP
.\setup.ps1
.\utp-verify\target\release\utp-verify.exe demo
```

Linux / macOS:

```bash
git clone https://github.com/yizhongzhang-cyber/UTP
cd UTP
bash setup.sh
./utp-verify/target/release/utp-verify demo
```

## What to contribute

- Bug reports with the command, spec or source file, and the full output
- New example specs under `examples/`
- Documentation fixes in `README.md`, `docs/README.md`, or `docs/index.html`
- Verifier, CLI, or language-front-end improvements

Please keep pull requests focused. Do not commit API keys, `.utp-config.json`, `mcp-config.json`, or machine-specific absolute paths.

维护者发布新版本、更新 banner、或把改动推到 GitHub 时，按 [docs/RELEASING.md](docs/RELEASING.md) 执行。

## Pull request checklist

- [ ] The demo still passes: `utp-verify demo`
- [ ] Relevant example specs still pass
- [ ] README or docs are updated if user-facing behaviour changed
- [ ] No secrets or local absolute paths are included
- [ ] If this is a version release, `docs/RELEASING.md` has been followed, including the banner version

## License

By contributing, you agree that your contribution is licensed under AGPL-3.0, the same license as this repository. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
