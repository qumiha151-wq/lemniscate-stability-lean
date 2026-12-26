# 纯膨胀解的半周期构造

[分类索引](../NearMinimum/README.zh.md) · [`Pure.branches`](../../SolitonClassification/NearMinimum/HalfCycleShooting.lean) · [闭曲线](../../SolitonClassification/NearMinimum/HalfCycleProfile.lean) · [渐近尺度](../../SolitonClassification/NearMinimum/HalfCycleScale.lean)

原有 [Ray 构造](../../SolitonClassification/Ray/ReturnTrip.lean)把第二个对称点的相位固定在波峰加整数个周期。对反射闭合，曲率的导数在该处为零就足够。现在把目标改成波峰加 `n` 个半周期，两种奇偶性在同一构造中得到处理。

- 在同一个参数矩形上，只改动相位方程的目标。原有的射击定理和另外两条边界条件仍然适用。
- 经过任意整数个半周期后，振子的导数为零。利用两个对称点延拓曲线，得到纯膨胀方程、反射对称、总转角 `2π` 和最小正周期。
- 对任一趋于无穷的半周期指标序列，端点趋向慢时间中心。最大应力和长度仍满足直径极限。

这里 `n` 是从起始截面到第二对称点的半周期指标。振荡段两半合起来的零点数需要再按截面核对。首项长度极限本身也不能推出绝对长度误差趋于零。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.HalfCycleScaleAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1660 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/HalfCycleScaleAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 3043 个声明，其中 2122 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
