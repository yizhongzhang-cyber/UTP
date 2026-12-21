'use strict';

const vscode = require('vscode');
const { execFile } = require('child_process');
const fs = require('fs');
const os = require('os');
const path = require('path');

/**
 * @param {vscode.ExtensionContext} context
 */
function activate(context) {
  const outputChannel = vscode.window.createOutputChannel('UTP Verify');
  const diagnostics    = vscode.languages.createDiagnosticCollection('utp-verify');
  const srcDiagnostics = vscode.languages.createDiagnosticCollection('utp-verify-src');

  // Decoration type for inline counterexample display
  const ceDecoration = vscode.window.createTextEditorDecorationType({
    after: {
      color: new vscode.ThemeColor('editorCodeLens.foreground'),
      fontStyle: 'italic',
      margin: '0 0 0 2em',
    },
  });

  context.subscriptions.push(outputChannel, diagnostics, srcDiagnostics, ceDecoration);

  // ── helpers ──────────────────────────────────────────────────────────────

  function getConfig() {
    const cfg = vscode.workspace.getConfiguration('utp-verify');
    return {
      exePath:    cfg.get('exePath', ''),
      z3Path:     cfg.get('z3Path', ''),
      autoVerify: cfg.get('autoVerify', false),
      pythonPath: cfg.get('pythonPath', 'python'),
      synthScript: cfg.get('synthScript', ''),
    };
  }

  /** Return the active editor's file path, or null with a warning. */
  function requireJsonFile() {
    const editor = vscode.window.activeTextEditor;
    if (!editor) {
      vscode.window.showWarningMessage('UTP Verify: no active editor.');
      return null;
    }
    const filePath = editor.document.uri.fsPath;
    if (!filePath.toLowerCase().endsWith('.json')) {
      vscode.window.showWarningMessage(
        'UTP Verify: the active file must be a .json spec file.'
      );
      return null;
    }
    return filePath;
  }

  /** Validate that the exe path is configured. */
  function requireExePath(cfg) {
    if (!cfg.exePath) {
      vscode.window.showWarningMessage(
        'UTP Verify: set "utp-verify.exePath" in your settings before running.'
      );
      return false;
    }
    return true;
  }

  /**
   * Resolve the synth.py path.
   * Priority: synthScript config → inferred from exePath → workspace root.
   */
  function resolveSynthScript(cfg) {
    if (cfg.synthScript) return cfg.synthScript;
    // exe is at <root>/utp-verify/target/<profile>/utp-verify.exe
    // synth.py is at <root>/synth.py
    if (cfg.exePath) {
      const exeDir = path.dirname(cfg.exePath);
      // walk up until we find synth.py or hit filesystem root
      let dir = exeDir;
      for (let i = 0; i < 6; i++) {
        const candidate = path.join(dir, 'synth.py');
        if (fs.existsSync(candidate)) return candidate;
        const parent = path.dirname(dir);
        if (parent === dir) break;
        dir = parent;
      }
    }
    // fall back: workspace root
    const folders = vscode.workspace.workspaceFolders;
    if (folders && folders.length > 0) {
      const candidate = path.join(folders[0].uri.fsPath, 'synth.py');
      if (fs.existsSync(candidate)) return candidate;
    }
    return null;
  }

  /**
   * Load .utp-watch.json from the workspace root.
   * Returns null if not found or invalid.
   */
  function loadWatchConfig() {
    const folders = vscode.workspace.workspaceFolders;
    if (!folders || folders.length === 0) return null;
    const cfgPath = path.join(folders[0].uri.fsPath, '.utp-watch.json');
    try {
      const text = fs.readFileSync(cfgPath, 'utf8');
      return JSON.parse(text);
    } catch {
      return null;
    }
  }

  /**
   * Find a watch entry for the given absolute file path.
   * Comparison is case-insensitive and normalises separators.
   */
  function findWatchEntry(filePath) {
    const watchCfg = loadWatchConfig();
    if (!watchCfg || !Array.isArray(watchCfg.watches)) return null;
    const folders = vscode.workspace.workspaceFolders;
    if (!folders || folders.length === 0) return null;
    const root = folders[0].uri.fsPath;
    const relSaved = path.relative(root, filePath).toLowerCase().replace(/\\/g, '/');
    return watchCfg.watches.find((w) => {
      const watchRel = (w.file || '').toLowerCase().replace(/\\/g, '/');
      return watchRel === relSaved;
    }) || null;
  }

  /**
   * Parse a counterexample line such as:
   *   "counterexample: from=10, amount=20"
   * and return a short inline annotation string, or null.
   */
  function extractCounterexample(stdout) {
    const lines = stdout.split(/\r?\n/);
    for (const line of lines) {
      const lower = line.toLowerCase();
      if (lower.includes('counterexample') || lower.includes('counter-example')) {
        const colon = line.indexOf(':');
        if (colon !== -1) {
          const vals = line.slice(colon + 1).trim();
          if (vals.length > 0) return vals;
        }
        return line.trim();
      }
    }
    return null;
  }

  /**
   * Parse stdout lines into VS Code Diagnostics and push them to the
   * collection for the given file URI.  Also applies inline counterexample
   * decorations to the active editor for the same file.
   */
  function applyDiagnostics(fileUri, stdout, collection) {
    const lines = stdout.split(/\r?\n/);
    const diags = [];
    let allPass = false;

    for (const line of lines) {
      const trimmed = line.trimStart();
      if (trimmed.startsWith('✓')) {
        allPass = true;
      } else if (trimmed.startsWith('✗') || trimmed.startsWith('\u2717')) {
        const msg = trimmed.replace(/^✗\s*/, '').replace(/^\u2717\s*/, '');
        diags.push(new vscode.Diagnostic(
          new vscode.Range(0, 0, 0, 0),
          msg || line,
          vscode.DiagnosticSeverity.Error
        ));
      } else if (trimmed.startsWith('?')) {
        const msg = trimmed.replace(/^\?\s*/, '');
        diags.push(new vscode.Diagnostic(
          new vscode.Range(0, 0, 0, 0),
          msg || line,
          vscode.DiagnosticSeverity.Warning
        ));
      }
    }

    if (allPass && diags.length === 0) {
      collection.set(fileUri, []);
    } else if (diags.length > 0) {
      collection.set(fileUri, diags);
    }

    // ── Inline counterexample decoration ───────────────────────────────────
    const ce = extractCounterexample(stdout);
    const editor = vscode.window.visibleTextEditors.find(
      (e) => e.document.uri.fsPath === fileUri.fsPath
    );
    if (editor) {
      if (ce) {
        editor.setDecorations(ceDecoration, [{
          range: new vscode.Range(0, 0, 0, 0),
          renderOptions: { after: { contentText: `⚡ ${ce}` } },
        }]);
      } else {
        editor.setDecorations(ceDecoration, []);
      }
    }
  }

  /**
   * Run the utp-verify executable with the given args.
   * Returns a Promise that resolves with { code, stdout, stderr }.
   */
  function run(exePath, args, z3Path) {
    return new Promise((resolve) => {
      const env = Object.assign({}, process.env);
      if (z3Path) env['UTP_Z3'] = z3Path;
      execFile(exePath, args, { env }, (err, stdout, stderr) => {
        const code = err ? (err.code ?? 1) : 0;
        resolve({ code, stdout: stdout || '', stderr: stderr || '' });
      });
    });
  }

  /**
   * Run a Python script with the given args.
   * Returns a Promise that resolves with { code, stdout, stderr }.
   */
  function runPython(pythonPath, scriptPath, args, extraEnv) {
    return new Promise((resolve) => {
      const env = Object.assign({}, process.env, extraEnv || {});
      execFile(pythonPath, [scriptPath, ...args], { env, timeout: 120000 },
        (err, stdout, stderr) => {
          const code = err ? (err.code ?? 1) : 0;
          resolve({ code, stdout: stdout || '', stderr: stderr || '' });
        }
      );
    });
  }

  // ── core verify logic (JSON spec) ────────────────────────────────────────

  async function verifyFile(filePath, { silent = false } = {}) {
    const cfg = getConfig();
    if (!requireExePath(cfg)) return;

    if (!silent) outputChannel.show(true);
    outputChannel.appendLine(`\n[UTP Verify] check ${path.basename(filePath)}`);

    const { code, stdout, stderr } = await run(
      cfg.exePath,
      ['check', '--spec', filePath, '--no-cache'],
      cfg.z3Path
    );

    if (stdout) outputChannel.appendLine(stdout);
    if (stderr) outputChannel.appendLine(stderr);
    outputChannel.appendLine(`[exit ${code}]`);

    const fileUri = vscode.Uri.file(filePath);
    applyDiagnostics(fileUri, stdout, diagnostics);

    if (!silent) {
      if (code === 0) {
        vscode.window.showInformationMessage('UTP Verify: spec verified ✓');
      } else {
        vscode.window.showErrorMessage('UTP Verify: verification failed — see Problems panel.');
      }
    }
  }

  // ── source file verify via synth.py ──────────────────────────────────────

  /**
   * Verify a source file entry from .utp-watch.json:
   *   1. synth.py auto --file <file> --func <func> --req <req> → tmp spec JSON
   *   2. utp-verify check --spec <tmp> → result
   *   3. Show in Problems panel (srcDiagnostics collection)
   */
  async function verifySourceFile(filePath, watch) {
    const cfg = getConfig();
    if (!cfg.exePath) return;

    const synthScript = resolveSynthScript(cfg);
    if (!synthScript) {
      outputChannel.appendLine('[UTP Verify] Cannot find synth.py — set utp-verify.synthScript in settings.');
      return;
    }

    const pythonPath = cfg.pythonPath || 'python';
    const tmpSpec = path.join(os.tmpdir(), `utp-src-${Date.now()}.json`);

    outputChannel.appendLine(
      `\n[UTP Verify] synth+check ${path.basename(filePath)}::${watch.func}`
    );

    // Step 1: synthesise spec
    const synthArgs = [
      'auto',
      '--file', filePath,
      '--func', watch.func,
      '--req',  watch.req,
      '--out',  tmpSpec,
    ];
    if (watch.lang) { synthArgs.push('--lang', watch.lang); }

    const synthEnv = cfg.z3Path ? { UTP_Z3: cfg.z3Path } : {};
    const synth = await runPython(pythonPath, synthScript, synthArgs, synthEnv);

    if (synth.stdout) outputChannel.appendLine(synth.stdout);
    if (synth.stderr) outputChannel.appendLine(synth.stderr);

    if (synth.code !== 0 || !fs.existsSync(tmpSpec)) {
      outputChannel.appendLine('[exit synth: failed — spec not written]');
      const fileUri = vscode.Uri.file(filePath);
      srcDiagnostics.set(fileUri, [new vscode.Diagnostic(
        new vscode.Range(0, 0, 0, 0),
        `UTP: spec synthesis failed for ${watch.func} — see Output panel`,
        vscode.DiagnosticSeverity.Warning
      )]);
      return;
    }

    // Step 2: verify spec
    const { code, stdout, stderr } = await run(
      cfg.exePath,
      ['check', '--spec', tmpSpec, '--no-cache'],
      cfg.z3Path
    );

    if (stdout) outputChannel.appendLine(stdout);
    if (stderr) outputChannel.appendLine(stderr);
    outputChannel.appendLine(`[exit ${code}]`);

    try { fs.unlinkSync(tmpSpec); } catch {}

    const fileUri = vscode.Uri.file(filePath);
    applyDiagnostics(fileUri, stdout, srcDiagnostics);
  }

  // ── command: checkSpec ────────────────────────────────────────────────────

  const checkCmd = vscode.commands.registerCommand('utp-verify.checkSpec', async () => {
    const filePath = requireJsonFile();
    if (!filePath) return;
    await verifyFile(filePath, { silent: false });
  });

  // ── command: sarif ────────────────────────────────────────────────────────

  const sarifCmd = vscode.commands.registerCommand('utp-verify.sarif', async () => {
    const filePath = requireJsonFile();
    if (!filePath) return;
    const cfg = getConfig();
    if (!requireExePath(cfg)) return;

    outputChannel.show(true);
    outputChannel.appendLine(`\n[UTP Verify] sarif ${path.basename(filePath)}`);

    const { code, stdout, stderr } = await run(
      cfg.exePath,
      ['check', '--spec', filePath, '--output', 'sarif', '--no-cache'],
      cfg.z3Path
    );

    if (stdout) outputChannel.appendLine(stdout);
    if (stderr) outputChannel.appendLine(stderr);
    outputChannel.appendLine(`[exit ${code}]`);

    if (stdout && stdout.includes('"$schema"')) {
      const saveUri = await vscode.window.showSaveDialog({
        defaultUri: vscode.Uri.file(filePath.replace(/\.json$/i, '.sarif')),
        filters: { 'SARIF files': ['sarif', 'json'] },
        title: 'Save SARIF output',
      });
      if (saveUri) {
        try {
          fs.writeFileSync(saveUri.fsPath, stdout, 'utf8');
          vscode.window.showInformationMessage(`SARIF saved: ${saveUri.fsPath}`);
        } catch (e) {
          outputChannel.appendLine(`[error] Could not write SARIF: ${e.message}`);
          vscode.window.showErrorMessage(`UTP Verify: could not save SARIF — ${e.message}`);
        }
      }
    }
  });

  // ── command: batchDir ─────────────────────────────────────────────────────

  const batchCmd = vscode.commands.registerCommand('utp-verify.batchDir', async () => {
    const cfg = getConfig();
    if (!requireExePath(cfg)) return;

    const folders = await vscode.window.showOpenDialog({
      canSelectFiles: false, canSelectFolders: true, canSelectMany: false,
      title: 'UTP Verify: select a spec directory',
    });
    if (!folders || folders.length === 0) return;
    const dir = folders[0].fsPath;

    outputChannel.show(true);
    outputChannel.appendLine(`\n[UTP Verify] batch ${dir}`);

    const { code, stdout, stderr } = await run(
      cfg.exePath,
      ['batch', '--dir', dir, '--output', 'results.txt'],
      cfg.z3Path
    );

    if (stdout) outputChannel.appendLine(stdout);
    if (stderr) outputChannel.appendLine(stderr);
    outputChannel.appendLine(`[exit ${code}]`);

    const summary = (stdout + stderr).split(/\r?\n/).find((l) => l.startsWith('Batch:'));
    if (summary) {
      if (code === 0) {
        vscode.window.showInformationMessage(`UTP Verify: ${summary}`);
      } else {
        vscode.window.showErrorMessage(`UTP Verify: ${summary} — see Output panel.`);
      }
    }
  });

  // ── command: repairFile ───────────────────────────────────────────────────

  const repairCmd = vscode.commands.registerCommand('utp-verify.repairFile', async () => {
    const cfg = getConfig();
    const editor = vscode.window.activeTextEditor;
    if (!editor) {
      vscode.window.showWarningMessage('UTP Verify: no active editor.');
      return;
    }
    const filePath = editor.document.uri.fsPath;
    const SOURCE_EXTS_CMD = new Set(['.py', '.ts', '.tsx', '.js', '.mjs', '.sol', '.go', '.rs']);
    const ext = path.extname(filePath).toLowerCase();
    if (!SOURCE_EXTS_CMD.has(ext)) {
      vscode.window.showWarningMessage('UTP Verify: open a source file (.py, .ts, .sol, .go, …) to repair.');
      return;
    }

    // Look up watch config entry for requirement
    const watch = findWatchEntry(filePath);
    if (!watch) {
      vscode.window.showWarningMessage(
        'UTP Verify: no watch entry for this file. Add it to .utp-watch.json first.'
      );
      return;
    }

    const synthScript = resolveSynthScript(cfg);
    if (!synthScript) {
      vscode.window.showWarningMessage('UTP Verify: cannot find synth.py — set utp-verify.synthScript.');
      return;
    }

    const pythonPath = cfg.pythonPath || 'python';
    outputChannel.show(true);
    outputChannel.appendLine(`\n[UTP Verify] repair ${path.basename(filePath)}::${watch.func}`);
    outputChannel.appendLine(`  requirement: ${watch.req}`);

    const repairArgs = [
      'repair',
      '--file', filePath,
      '--func', watch.func,
      '--req',  watch.req,
      '--max-rounds', '3',
    ];

    const synthEnv = cfg.z3Path ? { UTP_Z3: cfg.z3Path } : {};
    const result = await runPython(pythonPath, synthScript, repairArgs, synthEnv);

    if (result.stdout) outputChannel.appendLine(result.stdout);
    if (result.stderr) outputChannel.appendLine(result.stderr);
    outputChannel.appendLine(`[exit ${result.code}]`);

    if (result.code === 0) {
      vscode.window.showInformationMessage('UTP Verify: repair complete ✓ — file updated.');
    } else {
      vscode.window.showErrorMessage('UTP Verify: repair did not converge — see Output panel.');
    }
  });

  // ── command: openWatchConfig ──────────────────────────────────────────────

  const watchConfigCmd = vscode.commands.registerCommand('utp-verify.openWatchConfig', async () => {
    const wsFolders = vscode.workspace.workspaceFolders;
    if (!wsFolders || wsFolders.length === 0) {
      vscode.window.showWarningMessage('UTP Verify: open a workspace folder first.');
      return;
    }
    const cfgPath = path.join(wsFolders[0].uri.fsPath, '.utp-watch.json');
    if (!fs.existsSync(cfgPath)) {
      const template = JSON.stringify({
        watches: [
          {
            file: 'src/payments.py',
            func: 'transfer',
            req: 'moves amount between accounts, balances stay non-negative',
          },
        ],
        pythonPath: 'python',
        synthScript: '',
      }, null, 2);
      fs.writeFileSync(cfgPath, template, 'utf8');
    }
    const doc = await vscode.workspace.openTextDocument(vscode.Uri.file(cfgPath));
    await vscode.window.showTextDocument(doc);
  });

  // ── auto-verify on save ───────────────────────────────────────────────────

  const SOURCE_EXTS = new Set(['.py', '.ts', '.tsx', '.js', '.mjs', '.sol', '.go', '.rs']);

  const onSave = vscode.workspace.onDidSaveTextDocument(async (doc) => {
    const cfg = getConfig();
    const filePath = doc.uri.fsPath;
    const ext = path.extname(filePath).toLowerCase();

    // ── JSON spec path (unchanged) ──────────────────────────────────────────
    if (ext === '.json') {
      if (!cfg.autoVerify) return;
      if (!cfg.exePath) return;
      let text = '';
      try { text = doc.getText(); } catch { return; }
      if (!/["'](pre|post|states|components|producer|alphabet)["']/.test(text)) return;
      await verifyFile(filePath, { silent: true });
      return;
    }

    // ── Source file path ────────────────────────────────────────────────────
    if (!SOURCE_EXTS.has(ext)) return;
    const watch = findWatchEntry(filePath);
    if (!watch) return;   // not configured — do nothing silently
    await verifySourceFile(filePath, watch);
  });

  // Clear inline decorations when a different editor becomes active
  const onEditorChange = vscode.window.onDidChangeActiveTextEditor((editor) => {
    if (editor) {
      editor.setDecorations(ceDecoration, []);
    }
  });

  context.subscriptions.push(
    checkCmd, sarifCmd, batchCmd, watchConfigCmd, repairCmd, onSave, onEditorChange
  );
}

function deactivate() {}

module.exports = { activate, deactivate };
