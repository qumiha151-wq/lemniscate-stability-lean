# 五个输入还原为原稿的三行右端

[`coordinates` 与 `Extension.at_point`](../../Migration/Carrier/ChartRecovery/PhysicalCoordinates.lean) 读取七个实值未知量及两组时间权下的背景值。[`agree`](../../Migration/Carrier/ChartRecovery/PhysicalLoads.lean) 证明同一个解在每个 `t≤0`、每个角度都满足下面三条逐点等式。

| 频谱求解器的组合 | 原稿 `Correction.Site` 中的量 |
| --- | --- |
| `g₀/R+g₁` | `G`，式 (4.15) 加原点项 |
| `j₀+R j₁` | `J`，式 (4.16) |
| `R p+W_s` | `excess`，式 (4.17) |

`Extension` 要求延拓值在过去半轴上等于指定的物理量。局部系数在脉冲区等于正弦的倒数，离开该区域后相关脉冲项消失。通量分两种情形证明。脉冲区使用正的速度平方和密度，区外直接使用零通量，所以在转点无需求逆脉冲质量。

三行使用同一个连续商 `r`，由空间状态满足 `B−A=sin(q)r`。这些等式保留端点 `t=0`。

## 接续证明

[闭半轴上的嵌入图](../PhysicalChart/README.zh.md)恢复原稿的微分方程，在背景假设下给出过去各时刻的嵌入性、正性和二阶误差界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.ChartRecovery.PhysicalLoadsAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 210 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/ChartRecovery/PhysicalLoadsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.ChartRecovery` 中 156 个声明，其中 126 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
