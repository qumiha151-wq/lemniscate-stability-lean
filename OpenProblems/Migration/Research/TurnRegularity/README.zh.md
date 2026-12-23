# 不在转弯点除以正弦的求导法

[`Chart.Sound.strain` 和 `Chart.Sound.turn`](../../Migration/Carrier/MaterialPhase/TurnRegularity.lean) 从[角度方程和正质量](../ChartPositivity/README.zh.md)出发。设 $m=D(\sin^2 q+z^2)$、$\beta=I/m$，且 $b-a=\sin(q)r$，只要求 $r$ 对角度连续。则在整个角度轴上
$$
 b'=\beta-2\cos(q)r .
$$
在 $\sin q=0$ 的点，还能确定转弯处的通量和导数
$$
 I=3m\cos(q)r,\qquad b'=\cos(q)r .
$$

## 两侧极限和乘积的导数

在 $\sin q\ne0$ 时，直接对 $f/\sin^2 q$ 求导。由于正弦在每个零点的导数非零，所得导数公式在去心邻域成立。右侧连续，左右导数因此有相同极限，公式延伸到零点。

同时在零点，乘积 $\sin(q)r(q)$ 的差商只需要 $r$ 的连续性，得到 $b'=\cos(q)r$。联立两式就确定了通量。这个证明无需先对 $r$ 求导，也无需在零点微分带三次分母的积分。

`Chart.Sound.mass_q` 同时给出 $m$ 的导数。`Chart.from_solution` 检查真实脉冲在正弦零点的邻域消失，因此只需另外控制修正商的连续性。

## 接续证明

[向量应力与材料速度](../AngularStress/README.zh.md)先合并两个分量，再用倒数共轭变换表示材料速度。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MaterialPhase.TurnRegularityAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 121 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MaterialPhase/TurnRegularityAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MaterialPhase` 中 38 个声明，其中 30 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
