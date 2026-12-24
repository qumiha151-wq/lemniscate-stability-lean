# 三行非线性修正方程的实值解

[`Reflected.data`、`reconstruct` 和 `solution`](../../Migration/Carrier/CorrectionEstimates/NonlinearSolver.lean) 将五个显式分量送入修正闭球定理，并恢复同一个实值解及其三行方程。

## 定理的范围

固定 `k≥2`、`J≥k+55` 和 `0<κ≤1/10000`。假设背景剖面满足 [`ProfileBounds`](../../Migration/Carrier/CorrectionEstimates/RelativeMass.lean) 及 [`EndEstimate`](../../Migration/Carrier/CorrectionEstimates/FiveLoads.lean)。对充分大的 `N`，符合计数要求的热频带存在。每个这样的频带若满足 `Reflected`，就有 `x,s` 满足 `Solved`。

- 解的范数不超过 `e λ^(1/4)`，相对质量和根式满足 `Safe` 中的正性条件。
- 同一个实值空间状态 `s` 与全部解分量满足 `Records`。
- 高度、通量、质量的右端依次为 `g₀/R+g₁`、`j₀+R j₁`、`R p+W_s`。其中 `W_s` 为实际热解的慢平方项。

反射下高度和质量取正号，通量取负号。定理的前提只涉及参数与背景，无需再假设非线性输入的 Lipschitz 估计或线性右逆。

下一步是核对过去半轴的原始方程和实际背景构造。完整的简单初始曲线结论还需正则性与几何拼接。

## 接续证明

[三个物理右端的重组](../PhysicalLoads/README.zh.md)对同一个解逐点核对式 (4.15) 至 (4.17)，包括转点和闭半轴端点。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.CorrectionEstimates.NonlinearSolverAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 200 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/CorrectionEstimates/NonlinearSolverAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.CorrectionEstimates` 中 409 个声明，其中 253 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
