# 移动几何权重的精确尺度

[`rescale`、`sharp_rad`、`metric_multiplier` 和 `actual_weights`](../../Migration/Carrier/FieldAlgebra/MovingWeights.lean) 直接处理式 (4.14) 前使用的时变系数。对实际热延拓及全部容许的 `κ`，有一个共同的对数幂上界 `A`。下表的界适用于时间类型 `0,1,2`。

| 乘子 | 作用常数至多为 |
| --- | --- |
| `d/R`、`sin q/R`、`R²/M` | `A` |
| `1/d`、`1/R` | `A/e` |
| `d` | `A N^(−0.77)` |
| `M/R²` | `2A²` |

直接使用第 3 节的宽窗口会在倒数上多损失一个幂次。取窗口下界 `m = N^(−1.01)`，将实际厚度 `d` 换为 `m d/e`。它仍在原窗口内，且对数厚度只改变一个常数。于是同一乘子定理在空间点零给出 `m/(m d/e) = e/d`，再乘 `d/R` 即可。

另一个关键是 `R² ≤ 4M`。沿对数参数，`M` 是 `exp(2t)` 的非负仿射函数，复用已有的仿射倒数导数估计就能控制 `R²/M`。

## 接续证明

[闭球上的值与差分估计](../BallCalculus/README.zh.md)为两种估计分别追踪 N 的幂次，并证明非线性运算和解分量读出的统一界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.FieldAlgebra.MovingWeightsAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 196 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/FieldAlgebra/MovingWeightsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.FieldAlgebra` 中 179 个声明，其中 133 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
