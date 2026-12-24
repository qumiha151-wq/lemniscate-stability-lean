# 高频误差可以直接作为五项输入

[`high_error`](../../Migration/Carrier/SpectralData/HighResidual.lean) 证明一个可用于迭代的结论。固定 $k\ge2$ 和 $J\ge k+55$，取满足时间控制的厚度。当 $n$ 充分大时，对[五项输入空间](../FiveInputs/README.zh.md)中的每个 $u$，都能在同一个空间中找到唯一表示指定误差频谱的 $v$，并且

$$
 \|v\|\le n^{-0.01}\|u\|.
$$

## 哪些分量会变化

| 分量 | 误差频谱 |
| --- | --- |
| $G_1$ | 高度的频移项 |
| $P/R$ | 实际半径下质量修正的负值 |
| $G_0,J_0,J_1$ | 零 |

`mass_spectrum_even` 与 `correction_even` 证明两项关于角度都是周期的，且关于 $\pi/2$ 偶对称。[频谱界](../HighFrequencyGain/README.zh.md)因此可以直接换成五项空间的范数界。唯一性针对上表指定的五项频谱，未主张同一物理数据只能有一种分解。

## 方程如何使用误差

[时间域三行数据](../PhysicalData/README.zh.md)记作 $F$，高频截断后的数据记作 $F_+$。`HighError.equation` 证明高频解满足的方程右端恰为 $F_+(u)+F(v)$。误差可能含低频，因此 $v$ 保留全部输出频率。

## 接续证明

[高频误差算子的范数](../HighOperator/README.zh.md)证明复线性，并将逐输入界提升为统一的算子范数界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.SpectralData.HighResidualAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 172 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/SpectralData/HighResidualAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.SpectralData` 中 215 个声明，其中 130 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
