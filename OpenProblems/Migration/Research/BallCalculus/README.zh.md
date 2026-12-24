# 修正闭球上的统一 Fourier 估计

[`Estimate.mul`、`Uniform.mul`、`Uniform.sqrt` 和 `Uniform.inv`](../../Migration/Carrier/CorrectionEstimates/BallCalculus.lean) 分别追踪值与差分的大小。

`Uniform k κ ℓ a b P` 指在整个修正闭球上，类型 `ℓ` 的场 `P(x)` 由 `X N^a` 控制，而 `P(x)−P(y)` 由 `X N^b ‖x−y‖` 控制。`X` 至多增长一个对数幂，且对所有符合要求的热延拓统一。

| 运算 | 值的指数 | 差分的指数 |
| --- | --- | --- |
| 读取解分量 | `−1−15κ/4` | `0` |
| `P Q`，其中两者指数分别为 `(a,b)`、`(c,d)` | `a+c` | `max(a+d,b+c)` |
| `√(1+2P)−1` 或 `(1+P)⁻¹−1`，要求 `a<0` | `a` | `b` |

乘积的第一项须为类型零。对固定的非衰减系数，`Coeff` 只要求其乘法作用有界。`Fixed` 记录固定右端项的大小，可用于比整个闭球更精细的原点估计。

## 接续证明

[相对质量与正性](../RelativeMass/README.zh.md)验证式 (4.14) 的条件估计和正性，以平方差分解控制式 (4.17) 随修正变化的两项。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.CorrectionEstimates.BallCalculusAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 197 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/CorrectionEstimates/BallCalculusAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.CorrectionEstimates` 中 90 个声明，其中 64 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
