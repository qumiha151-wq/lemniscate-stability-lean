# 相对质量与分母正性

[`ProfileBounds.contrast_bound`、`ProfileBounds.safe`、`ProfileBounds.mass_change` 和 `mass_difference`](../../Migration/Carrier/CorrectionEstimates/RelativeMass.lean) 在 `ProfileBounds` 列出的背景估计下验证式 (4.14) 的量级和式 (4.17) 的修正部分。

用 `U=(z−dc)/R` 计算 `(z²−d²c²)/R² = U²+2(dc/R)U`。乘以 `R²/M` 后，与 `D−1` 合成相对质量。其倒数减一给出 `C−1`。四个场的值至多为对数幂乘 `N^(−κ/4)`，解变量的 Lipschitz 常数至多为对数幂除以 `e`。充分大的尺度上，整个闭球都有 `1+2b>1/2` 和 `1+2a>1/2`。

设 `z₀` 为零修正时的斜率。利用 `(D−D_p)(D+D_p)=2εB`，质量的非线性差分只需两个系数。

| 所乘变量 | 系数 |
| --- | --- |
| `RB` | `[(s²+z²)·2/(D+D_p)−M]/R²` |
| `Y′` | `[D_p(z+z₀)−2dc]/R` |

这样保留了完整差分，并避免除以延拓后的 `ε`。本组验证两项的闭球界和原点消失性。背景估计、原点质量以及与物理方程逐点对应的验证另列。

## 接续证明

[五个右端项的统一界](../FiveLoads/README.zh.md)从明确列出的背景界推出五个分量的值界和差分界，包括脉冲局部化和带时间权的端部质量。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.CorrectionEstimates.RelativeMassAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 198 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/CorrectionEstimates/RelativeMassAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.CorrectionEstimates` 中 254 个声明，其中 143 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
