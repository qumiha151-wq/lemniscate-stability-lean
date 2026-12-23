# 两个高频误差的最终幂次

[`high_prices` 与 `high_small`](../../Migration/Carrier/TimeSynthesis/HighFrequencyGain.lean) 在[实际半径](../MovingRadius/README.zh.md)下证明第 3 节的两个高频误差界，并加强高度一项。令 $k\ge2$、$J\ge k+55$，固定厚度控制中的常数。对充分大的 $n$，以下估计对所有满足控制的厚度、所有高频五项输入统一成立。记 $K$ 为输入振幅。

| 误差 | 频谱的逐点上界 |
| --- | --- |
| 高度方程中由厚度变化带来的项 | $n^{-0.25}K\mu E_k$ |
| 按实际半径归一化的质量修正 | $n^{-0.01}K E_k$ |

## 为什么幂次不同

设 $D=n^{0.48}$，$F=n^{0.74}$。从显式常数中先把幂次完整提出来。高度只付出 $D/F=n^{-0.26}$，质量还需要乘以上半径与实际半径之比，得到 $n^{0.24}D/F=n^{-0.02}$。这两条等式分别见 `height_power` 与 `mass_power`。

剩余因子都是常数和有限次对数幂的和与积。`LogBound` 证明它们至多是 $C(1+\log n)^p$，其中 $C,p$ 与 $n$ 和输入无关。两项各留出 $0.01$ 的指数吸收全部对数损失。证明覆盖频率抵消到零的情况，无需另行排除一段输出频率。

这里控制的是高频逆算子的两项误差。要得到整个线性问题的右逆，仍需低频构造和误差迭代。

## 接续证明

[整组空间解的一次积分](../CommonIntegral/README.zh.md)证明两套逆算子在共同定义域中绝对可积，并将积分与每个连续线性观测交换。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TimeSynthesis.HighFrequencyGainAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 166 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TimeSynthesis/HighFrequencyGainAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TimeSynthesis` 中 577 个声明，其中 406 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
