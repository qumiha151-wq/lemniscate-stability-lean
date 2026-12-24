# 高应力闭曲线有多长

[下界定理](../../SolitonClassification/Limits/MinimumPeriod.lean) · [整列收敛](../../SolitonClassification/Limits/ShortestProfiles.lean) · [椭圆与直径](../Limits/README.zh.md) · [能量与乘积](../Bending/README.zh.md) · [原稿](../HighStress/DiameterChains.md) · [核验记录](verification.json)

沿用[高应力极限的记号](../Limits/README.zh.md)。$L$ 是一个闭合周期的长度，$A^2$ 是最大应力。取 $\gamma=4\pi/\ell^2$、$\omega=\sqrt{\gamma/3}$、$D=3\omega$，其中 $\ell$ 为标准双扭线的长度。对任意一列 $A\to\infty$ 的闭合自相似浸入曲线，

$$
\liminf \frac LA\ge\Lambda_*,\qquad
\Lambda_*=2D(1+1/\gamma).
$$

[Lean 中的表述](../../SolitonClassification/Limits/MinimumPeriod.lean)更便于直接应用。给定任意 $b<\Lambda_*$，所有最大应力充分大的曲线都满足 $L/A>b$。门槛只依赖于 $b$，对转数、应力最小值、遍历次数没有限制。仅重复曲率及支撑函数的周期未必使位置闭合，不能直接用本定理。

## 两段行程

如果 $L/A\to\Lambda_*$，取任意最大应力点作为弧长起点，将其应力方向旋到正实轴。设 $t$ 为从起点算起的弧长除以 $A$，$Y$ 为位置除以 $A$，$W$ 为应力向量除以 $A^2$。在下列两个闭区间上，整列 $Y,W$ 一致趋于表中的函数。表中实数代表实轴上的向量。

| 区间 | 位置极限 | 应力极限 |
| --- | --- | --- |
| $-1/\omega\le t\le1/\omega$ | $\gamma t$ | $1-\omega^2t^2$ |
| $1/\omega\le t\le1/\omega+2D$ | $1/\omega+D-t$ | $0$ |

同一条直径从 $-D$ 到 $D$ 以速率 $\gamma$ 走过，再以速率 $1$ 返回。[转数为零的旋转膨胀解](../RotatingExpanders/README.zh.md)给出达到首项下界的实际序列。[下一阶对数修正](../HighStress/LogarithmicLength.md)还需要单独的误差估计。

## 证明要点

1. [闭合周期不能缩到零](../../SolitonClassification/Limits/PassingPeriods.lean)。否则每个固定位置的参数都能按周期移到越来越靠近零的地方，极限位置只能是常量。这与最大应力点的速度为 $\gamma>0$ 矛盾。
2. [椭圆](../../SolitonClassification/Limits/EllipseLength.lean)的两个长轴顶点相距 $2D$。沿整个周期在这两个点之间往返，至少要用 $4D/\gamma>\Lambda_*$ 的时间。
3. [直径](../../SolitonClassification/Limits/ClosedDiameter.lean)的去程持续 $2/\omega$。位置的 Lipschitz 常数至多为 $1$，回程至少要用 $2D$。两者之和就是 $\Lambda_*$。
4. 取等时，[回程的每一点都被两个端点的距离界唯一确定](../../SolitonClassification/Limits/SaturatedChord.lean)。其速度是 $1$，所以应力必为零。对齐最大应力方向后，所有收敛子列都有同一个极限，[紧性](../../SolitonClassification/Limits/UniformTrace.lean)给出整列的一致收敛。

## 复核

在 [SolitonClassification](../../) 目录用 Lean 4.33.1 运行 `lake build SolitonClassification.Limits.PeriodAudit`。新增 10 个模块均无警告，依赖图含 240 个模块。复用的依赖按源码、编译对象和直接依赖的 SHA-256 核对。[公理检查](../../SolitonClassification/Limits/PeriodAudit.lean)覆盖 `ClosedSimilarity.Limits` 中的 501 个声明和 376 个定理，包含此前的极限形状证明。公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。
