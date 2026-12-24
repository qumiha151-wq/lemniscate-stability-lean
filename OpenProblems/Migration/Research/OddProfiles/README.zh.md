# 奇频热解的常驻项和余项

[`standing_bound`、`odd_derivative`、`odd_localized` 和 `odd_sign`](../../Migration/Carrier/ProfileConstruction/OddProfiles.lean) 将式 (4.9) 用于修正方程所选的频带。先把第一谐波分开，只有其余部分乘以 `exp(−αt)`，其中 `0≤α≤1/2`。第一谐波的振幅介于 `e` 和 `5e` 之间，按不随时间变化的乘子处理。

| 分量 | 未截断的余项上界，省略对数因子 |
| --- | --- |
| 高度 | `N^(-1.01)` |
| 斜率 | `N^(-0.78)` |
| 二阶导数和连续斜率商 | `N^(-0.55)` |
| 斜率的时间导数 | `N^(-0.32)` |

局部界使用[共同截断](../PulseExtension/README.zh.md)的二阶消失和光滑频带的差分消去。`heat_local_height`、`heat_local_slope` 和 `heat_local_bend` 证明恢复第一谐波后，脉冲区的三项仍以 `e=N^(-1−7κ/2)` 为界。`odd_identity` 在整个圆上成立，`odd_past` 把全时间延拓与原始热解逐点对齐。

## 接续证明

[非线性嵌入图与终点公式](../ActualChart/README.zh.md)从局部包络构造实际图解，验证原方程和式 (4.1)–(4.2)。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.ProfileConstruction.OddProfilesAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 214 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/ProfileConstruction/OddProfilesAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.ProfileConstruction` 中 163 个声明，其中 122 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
