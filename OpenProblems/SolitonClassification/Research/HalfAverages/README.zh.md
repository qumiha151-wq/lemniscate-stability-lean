# 相邻曲率零点之间的平均量

从曲率零点出发，到下一零点为止走了半波。设 $x,y$ 为约化位置，$w$ 为相对应力，$C$ 为相位半周期乘以 $\sqrt 2$。在极限相似系数 $(1,0)$ 下，四个状态量的半波位移乘以 $A^2$ 后趋于

$$\frac C w\left(\gamma+\frac{x^2-y^2}{3},\,\frac{2xy}{3},\,-\frac{2wx}{3},\,-\frac y3\right).$$

[`common_mean`](../../SolitonClassification/Sheets/HalfVelocity.lean) 同时处理两个半波起点，并允许相似系数在极限值附近变化。

## 两个起点为什么给出同一结果

将每个速度写成平均量加周期原函数的导数。当两端曲率都为零，原函数的端点值相同。[`Zero.shape`、`Zero.body`、`Zero.spin`](../../SolitonClassification/Sheets/ZeroPhase.lean) 分别核对振子、约化位置和应力及角度分量。对第四个分量，取的是实数转角的变化率。

## 如何用于实际轨道

- [`Prepared.half_pulse`](../../SolitonClassification/Sheets/HalfPrepared.lean) 同时给出位移和它对初态的一阶变化。[`Windows.local_offset`](../../SolitonClassification/Sheets/TwoWindows.lean) 将[两个半波的局部比较](../TwoLaunches/README.zh.md)具体化。
- [`Series.full_sample`](../../SolitonClassification/Sheets/AdvanceSeries.lean) 将两次半波合成与实际曲线的一整波精确对应。[`Series.first_order`](../../SolitonClassification/Sheets/FixedAdvances.lean) 允许起点和角度基准随曲线变化，给出任意固定波数的一阶位移。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Sheets.HalfAveragesAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1479 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Sheets/HalfAveragesAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Sheets` 中 242 个声明，其中 158 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
