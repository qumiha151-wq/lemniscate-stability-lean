# 高度、通量与质量的五个输入

[`ProfileBounds.height_load`、`ProfileBounds.flux_load`、`ProfileBounds.mass_load` 和 `ProfileBounds.bounded`](../../Migration/Carrier/CorrectionEstimates/FiveLoads.lean) 给出同一个对数幂上界下的五个估计。前提是前一组列出的 `ProfileBounds`，以及带时间权的端部斜率除以 `R` 后满足 `N^(−0.42)` 界，即 `EndEstimate`。

| 输入 | 时间类型 | 组合方式 |
| --- | --- | --- |
| `g₀,g₁` | `0,1` | `g₀/R+g₁` |
| `j₀,j₁` | `0,1` | `j₀+R j₁` |
| `p` | `0` | `R p+W_s`，固定慢质量已单独求解 |

五个分量的值在整个闭球内至多为对数幂乘 `λ⁴/N`，其 Lipschitz 常数至多为对数幂乘 `λ^(1/4)`。其中 `r_* λ^(1/4)=λ⁴/N`。

通量估计先在脉冲支集形成带权的乘积，随后才乘相对质量的倒数。这样即使背景斜率含有非衰减的谐波，参与 Fourier 估计的乘积仍有衰减。端部质量交叉项使用 `−0.78−0.42=−1.20`，斜率平方使用 `−0.615−0.42=−1.035`。

这里证明显式输入的界。背景的构造、对称性和输入重组的方程核对是独立步骤。

## 接续证明

[非线性修正方程的条件解](../NonlinearSolver/README.zh.md)验证全部反射符号，在背景估计和对称性下得到实际五分量映射的不动点，并恢复三行方程。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.CorrectionEstimates.FiveLoadsAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 199 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/CorrectionEstimates/FiveLoadsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.CorrectionEstimates` 中 309 个声明，其中 170 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
