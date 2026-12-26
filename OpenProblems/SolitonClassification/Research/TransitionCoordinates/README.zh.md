# 从中心到两端的径向估计

[`Radial.core_uniform`](../../SolitonClassification/NearMinimum/UniformRadialData.lean) · [过渡坐标](../../SolitonClassification/NearMinimum/TransitionCoordinates.lean) · [分类证明索引](../NearMinimum/README.zh.md)

从[唯一的中心标记](../UniqueMark/README.zh.md)沿两个方向走，记向外弧长为 $s\ge0$，$r=(1+s)^{1/3}$。曲率和载荷取向外定向，支撑数据取

$$
 Z(s)=(k/r,\ k_s/r^2,\ -F/r^3,\ G/r^3).
$$

## 径向内段

在从中心标记到任一固定径向内点的整段上，

$$
 \sup_s \left\|Z(s)-(0,0,0,s/(1+s))\right\|\longrightarrow0 .
$$

这里的内点由 `Radial.start` 指定。这个一致极限也控制 $s\to\infty$ 且 $s/A\to0$ 的中间范围。

- $s$ 有界时，直接用中心标记处的原尺度直线极限。
- $s$ 发散时，[弦估计](../../SolitonClassification/NearMinimum/RadialScaling.lean)给出位置除以向外距离的极限。在长度为 $O(1/r)$ 的局部窗口上，归一化载荷趋于轴向常量。由[直线载荷定理](../../SolitonClassification/Excess/StraightLoad.lean)得到完整支撑数据的极限。

## 接近振荡段

用 $t$ 表示端点坐标，径向内点在 $t=-\rho/2$，其中 $\rho$ 是首次接触半径。`Radial.run` 给出从中心标记到该坐标的真实弧长。若 $t_i\to t>-1$，则

$$
 \frac{s_i}{DA_i}\longrightarrow 1+t,\qquad
 \frac{1/r_i}{(DA_i)^{-1/3}}\longrightarrow (1+t)^{-1/3}.
$$

当 $-\rho/2\le t<0$ 时，数据趋于 $(0,0,0,1)$。当 $t_i\to0$ 时，径向与振荡坐标中的数据有相同的极限。这个换算允许两端用同一套截面条件。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.TransitionCoordinatesAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1589 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/TransitionCoordinatesAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 167 个声明，其中 137 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
