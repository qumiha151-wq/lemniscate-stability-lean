# 实际曲线非圆椭圆极限的轴比

记 $H$ 为峰值应力，$m$ 为最小应力与峰值应力之比。令 $t_*\in(0,1)$ 表示[轴比方程](../Oscillator/README.zh.md)的唯一解，近似值只用于辨认。以下证明使用精确方程。

## 已证明的结论

给定 $\delta,\varepsilon>0$ 和上界 $B$。对两种归一化下的非常曲率闭浸入自相似解，假设 $m\ge\delta$，选一个按 $\sqrt H$ 缩放的支撑周期 $u$，其切向总转角 $\alpha$ 是 $\pi$ 的整数倍。若 $u\le B$ 或 $|\alpha|\le B$，则在 $H$ 充分大时

$$
|m-1|<\varepsilon\qquad\text{或}\qquad |m-t_*^2|<\varepsilon .
$$

| 使用情形 | 对应的 Lean 结论 |
|---|---|
| 任意满足条件的支撑周期，允许重复 | [`alternatives`](../../SolitonClassification/Limits/ClosedAlternatives.lean) |
| 已知 $m\le 1-\eta$，其中 $\eta>0$ 固定 | [`away_from_circle`](../../SolitonClassification/Limits/ClosedAlternatives.lean) 只剩第二项 |
| 整条闭曲线，取缩放长度或绝对总转角有界 | [`closed_localization`](../../SolitonClassification/Limits/ClosedLocalization.lean) 自动验证转角条件 |
| 已取收敛子列，极限为椭圆 | [`drift_selection`](../../SolitonClassification/Limits/AxisDichotomy.lean) 给出轴比精确等于 $1$ 或 $t_*$ |

这些结论允许旋转与膨胀并存。整条曲线的结论不要求给定起点，也不要求曲线是单覆盖。[圆形极限的判别](../AxisChoice/README.zh.md)进一步证明第一项只可能来自双拐点支撑族，这里取足够小的误差。

## 从实际曲线到三次多项式

[移动弧长原点](../../SolitonClassification/Limits/MarkedReturn.lean)把相位原点的处理与应力极大点的选择分开，并保留实数转角。以 $Y$ 和 $W$ 表示缩放位置和应力的极限，$e=W/|W|$。两个负载分量和应力方向由

$$
x+iy=Y\overline e/\sqrt{|W|},\qquad
e^{2i\psi}=(e\,\overline{e(0)})^2
$$

[直接恢复](../../SolitonClassification/Limits/ObservableLimit.lean)。所以[带旋转的平均化](../MixedFlux/README.zh.md)所需的慢变量收敛都可推出，得到[极限积分为零](../../SolitonClassification/Limits/PhysicalIntegral.lean)。

## 同时计算两种方向

设 $t$ 是极限轴比，$\xi$ 是谐振子角。用一个全局光滑的实函数表示拉伸圆的方向角

$$
\beta=\xi+\arctan\frac{(t-1)\sin\xi\cos\xi}{\cos^2\xi+t\sin^2\xi}.
$$

分母始终为正。[`Bearing.rate`](../../SolitonClassification/Limits/TiltDerivative.lean) 证明 $d\beta/d\xi=t/(\cos^2\xi+t^2\sin^2\xi)$。在 $k$ 个半圈的端点有 $\beta=k\pi$。对取向 $\sigma=\pm1$，[两个负载分量](../../SolitonClassification/Limits/OrientedDensity.lean)分别为

$$
x=a\sin(2\beta),\quad y=\sigma(a\cos(2\beta)-d),\qquad
a=\frac{\sqrt{3\gamma}(1-t^2)}{2t},\quad
d=\frac{\sqrt{3\gamma}(1+t^2)}{2t}.
$$

因此[极限积分的虚部](../../SolitonClassification/Limits/EllipseDrift.lean)精确等于

$$
\frac{\sigma k\pi a}{\omega t}\,Q\left(\frac{(1-t^2)^2}{4t^2}\right).
$$

非圆时 $a>0$，应力回到峰值要求 $k\ge 1$，只剩 $Q=0$。最后借助[支撑周期紧性](../../SolitonClassification/Limits/CompactSupports.lean)把子列结论变成统一估计。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.EccentricAudit`。本组 21 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 713 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/EccentricAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 4154 个声明，其中 3191 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
