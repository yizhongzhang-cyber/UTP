# UTP Verify — VS Code Extension

Inline diagnostics and SARIF output for `.json` spec files verified by `utp-verify`.

## Features

- **UTP: Verify current JSON spec** — runs `utp-verify check` on the open `.json` file and surfaces `✗`/`?` lines as Problems panel diagnostics.
- **UTP: Produce SARIF for current spec** — runs `check --output sarif` and prints to the Output channel; offers a Save dialog to persist the `.sarif` file.

## Local development (no marketplace install needed)

```powershell
cd vscode\utp-verify
code --extensionDevelopmentPath=.
```

This opens a new VS Code Extension Development Host window with the extension loaded. Open any `.json` spec file there and run the commands from the Command Palette (`Ctrl+Shift+P`).

## F5 debugging

Open `vscode\utp-verify` as a folder in VS Code, then press **F5**. The included `.vscode/launch.json` launches an Extension Development Host automatically.

## Configuration

Set these in your VS Code `settings.json` (or via **File → Preferences → Settings → Extensions → UTP Verify**):

| Setting | Description |
|---|---|
| `utp-verify.exePath` | Absolute path to `utp-verify.exe`, e.g. `E:\Project\UTP\utp-verify\target\release\utp-verify.exe` |
| `utp-verify.z3Path` | Absolute path to `z3.exe` (becomes `UTP_Z3`), e.g. `E:\Project\UTP\tools\z3-5.5.0-x64-win\bin\z3.exe` |

Both paths must be set before running any command.

## Requirements

- VS Code 1.80 or later
- A built `utp-verify` binary (`cargo build --release` in `utp-verify\`)
- Z3 5.5.0 (`tools\z3-5.5.0-x64-win\bin\z3.exe`)

## File layout

```
vscode\utp-verify\
  package.json          Extension manifest
  src\extension.js      Main extension code (CommonJS)
  .vscode\launch.json   F5 debug configuration
  README.md             This file
```
