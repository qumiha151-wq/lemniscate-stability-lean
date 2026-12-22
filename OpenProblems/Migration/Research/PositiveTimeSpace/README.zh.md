# 正时间的任意阶空间正则性

[`spatial_gain`](../../Migration/Carrier/Smoothing/PositiveTimeSpace.lean) 证明，在 $[a,b]$ 上满足等速方程的曲线，对任意 $a<c\le b$ 和自然数 $j$，第 $j$ 阶空间导数在 $[c,b]\times\mathbb R$ 上联合连续。`smooth_terminal` 特别给出终点切片的光滑性。结论适用于任意固定惩罚系数，也适用于已换成等速坐标的三段自由运动。

## 一次增益怎样得到

记 $u_n$ 和 $v_n$ 为位置和非线性余项的第 $n$ 个傅里叶系数。[`cf_time`](../../Migration/Carrier/Smoothing/ModeDissipation.lean) 先延拓连续速度再积分，得到包括两端单侧导数在内的方程

$$
 u_n'=v_n-\lambda(t)^{-4}|n|^4u_n .
$$

设 $\lambda^{-4}\ge D>0$，记 $w_n=(1+|n|)^j$。若在 $[a,b]$ 上 $w_n|u_n|\le A_n$，$w_n|v_n|\le B_n$，则 `cutoff_bound` 给出

$$
 w_n |n|^4 |u_n(t)|
 \le \frac{(b-a)B_n+A_n}{D(c-a)}\qquad(c\le t\le b).
$$

证明对 $w_n(t-a)u_n$ 的模长平方取最大值。它在起点为零。若最大值在终点，左导数依然非负。这个估计不需要先对变系数方程写出积分核。

## 迭代

非零频率上 $(1+|n|)^4\le 16|n|^4$，常数项由连续性控制。`fourth_gain` 把上式对所有频率求和，主项获得四阶，余项消耗三阶。`all_moments` 从已有的三阶加权绝对和出发，在逐次缩小的时间区间上每次提高一阶。右端点始终保留。

这里的任意阶导数指空间导数。联合时间光滑性还需要证明速度公式可以与空间求导交换。

## 接续证明

[两个接缝处的联合光滑性](../JointRegularity/README.zh.md)把时间方程积分后对空间求导，逐阶证明联合正则性。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Smoothing.PositiveTimeSpaceAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 829 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Smoothing/PositiveTimeSpaceAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Smoothing` 中 116 个声明，其中 107 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
