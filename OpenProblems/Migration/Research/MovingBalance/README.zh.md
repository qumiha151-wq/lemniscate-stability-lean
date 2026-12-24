# 修正后的两行方程

令 `W = E + 2d cos q · z`，其中 `E` 是约化质量余项，`z` 是已求出的真实低频斜率。把均值修正常数 `C` 加到 `b` 上，不改变 `b′` 和 `r`。将零均值原函数的移位时间导数 `ΔI` 加到参考通量上。

[`repair_equation`、`repaired_middle` 和 `repaired_mass`](../../Migration/Carrier/LowMass/MovingBalance.lean) 验证精确守恒律和输入修正。五个输入中只改两项。

| 输入 | 修正 | 对数幂以外的上界因子 |
| --- | --- | --- |
| `J₀` | `F − ΔI` | `N^(−3/100)` |
| `p` | `−d² cos² q · C / R` | `N^(−154/100)` |

最后一项使用 `M = sin² q + d² cos² q` 和 `P = R p`，正好消去固定均值修正留下的额外质量。

## 接续证明

[低频误差算子](../LowErrorMap/README.zh.md)组装八个空间分量，将误差写成范数趋于零的复线性算子。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.LowMass.MovingBalanceAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 185 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/LowMass/MovingBalanceAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.LowMass` 中 163 个声明，其中 116 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
