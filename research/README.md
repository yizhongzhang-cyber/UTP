# UTP Research

本目录存放与 **utp-verify 工具开发平行的理论研究工作**，与主目录互不干扰。

## 目录结构

```
research/
├── lean/     Lean 4 研究性证明（新定理、桥定理、扩展）
├── docs/     论文草稿、技术报告
└── README.md 本文件
```

## 与主目录的关系

| 主目录 | research/ |
|--------|-----------|
| `utp-verify/` — Rust 工具实现 | 不涉及 |
| `lean/` — 工具配套 Lean 证明 | 可引用，但不修改 |
| `docs/` — 工具文档 | `research/docs/` 存放论文草稿 |

## 当前研究方向（2026-12-19 更新）

### 1. CSP 两层桥定理（✅ 已落地）
`lean/csp_r1_r3_afp.lean`（观测变量版 R1–R3 代数律：幂等、交换、不动点刻画）与
`lean/csp_bridge.lean`（`liftTrace` 嵌入：迹层健康性 ⇒ AFP 层 R1/R2 不动点，R3 在
wait=false 子空间上精确）均机器核查通过。

**新增（组合精化律）：** `lean/csp_composable_refinement.lean` 证明
`shuffle_mono`（P1 ⊑ Q1 → P2 ⊑ Q2 → P1∥P2 ⊑ Q1∥Q2）与
`liftTrace_refines_mono`（嵌入保精化）。这是并发验证免乘积展开的理论依据：
组件级精化结论可直接组合，无需重开 interleaving BMC。

### 2. 高阶不可归约性一般定理（✅ 已推广）
`lean/higher_order_cert.lean` 在原有 `ho_no_uniform_bound` 之上新增：
`ho_no_indexed_bound`（任意索引化界函数 β 与索引 k 均存在分离见证 fBad (β k)）与
`ho_strict_subid_threshold`（严格亚恒等阈值 Δ 下有界检查族不能覆盖全终止），
`ho_boundary_extended` 聚合全部结论。

### 3. pGCL 关系嵌入完整版（✅ 已落地）
`lean/pgcl_cert.lean`（Mathlib4 MeasureTheory）已完成关系式（非确定性）Design 的
计数测度嵌入 `liftRelational`，含可测性侧条件 `RelPostMeasurable`、核质量定理
`relational_kernel_mass`、以及确定性嵌入为其退化情形（`liftRelational_singleton_kernel`、
`wp_relational_singleton`）。

### 4. refine-loop 终止条件（✅ 已落地）
`lean/refinement_chain_cert.lean`：有限状态空间上严格精化使度量严格递减
（`design_measure_strict`），严格精化无环（`no_strict_cycle`），链长受
`n + n²` 界限（`chain_length_bounded`），故 refine-loop 必然终止（`loop_terminates`）。

## 论文目标

- **期刊：** STTT（Software Tools for Technology Transfer）
- **预印本：** arXiv，开源后同步发布
