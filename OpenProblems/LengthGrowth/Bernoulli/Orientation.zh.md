# 低能量自由弹性流只有两种极限形状

[统一定理](BernoulliFlow/TwoShapes.lean) · [固定双扭线](BernoulliFlow/SmoothLimit.lean) · [固定圆](../OneTurn/OneTurnFlow/RoundTheorem.lean) · [核验记录](orientation-verification.json) · [返回长度专题](../../Topics.zh.md#长度增长)

设一条光滑闭浸入曲线在全部正时间上按自由弹性流作纯法向运动。记长度为 $L$，有向曲率为 $k$，弧长为 $s$，转数为 $m$，写

$$
U=L\int k^2\,ds.
$$

**只要在某个时刻 $U\le 4\pi^2+74$，按长度归一化后，整条曲线就光滑收敛到固定的圆或固定的伯努利双扭线。** 转数决定是哪一种。

| 转数 | 单位长度的极限 | $U$ 的极限 | $L(t)/t^{1/4}$ 的极限 |
| --- | --- | --- | --- |
| $m=\pm1$ | 一次绕行的圆 | $4\pi^2$ | $2^{1/4}\,2\pi$ |
| $m=0$ | 一次绕行的双扭线 | $36\pi$ | $30^{1/4}\ell$ |

这里 $\ell$ 是标准模型 $\beta(v)=\sin v/(1+i\cos v)$ 的一周长度。全时解的存在是前提。定理还给出两种较宽的入口。

- 转数非零时，$U<16\pi^2$ 就足以得到第一行。等号处还要允许二重圆，见[非零转数定理](../OneTurn/README.zh.md)。
- 转数为零时，到一次双扭线平移轨道的[归一化曲率均方根距离](Entry.zh.md)不超过 $0.325$ 就足以得到第二行。

## 固定极限是什么意思

以弧长重参数化曲线，把空间位置除以 $L(t)$，允许沿曲线移动参数起点。**不需要随时间平移或旋转平面。** 曲线以及每一阶归一化弧长导数都在整个实参数轴上一致收敛，时间趋于无穷时无需取子列。

双扭线情形下，设 $B$ 为标准模型的弧长表示，$\rho=\ell/(2\pi)$。存在两个与时间无关的常数 $b\in\mathbb R$ 与 $u\in\mathbb C$，其中 $|u|=1$，使极限为

$$
x\longmapsto \ell^{-1}u B(\ell x+\rho b).
$$

[单位长度标架](BernoulliFlow/UnitFrames.lean)定义了比较的两条曲线。上述量词顺序见 [SmoothLimit](BernoulliFlow/SmoothLimit.lean)。

## 为什么方向和位置能固定下来

1. [实际流的收缩](Evolution.zh.md)控制各阶曲率到模型轨道的距离。为了避免对最佳相位求导，在周长 $2\pi$ 的参数中取[平均值为零的切向速度](BernoulliFlow/MeanDrift.lean) $V=\langle G\rangle-G$，按[平均漂移](BernoulliFlow/OriginShift.lean)移动起点。这里 $G$ 是弧长标签的漂移。
2. 记归一化曲率为 $K$，$F=K''+K^3/2$。用重标时间 $d\tau=(2\pi/L)^4dt$ 计算，[切线的角速度](BernoulliFlow/AngularMotion.lean)为 $VK-F'$，曲率的时间导数是它的空间导数。这两项在模型上都为零。因而它们的[误差可积](BernoulliFlow/ExponentialTail.lean)，得到全时间的[固定相位](BernoulliFlow/FixedPhase.lean)和[固定方向](BernoulliFlow/DirectionLimit.lean)。
3. 除以 $L/(2\pi)$ 的位置向量 $Y$ 满足[演化方程](BernoulliFlow/PositionMotion.lean)

   $$
   \partial_\tau Y=-FN+VT-\langle KF\rangle Y.
   $$

   最后一项的系数趋于严格正数。由[阻尼估计](BernoulliFlow/Damping.lean)与[模型恒等式](BernoulliFlow/ReferencePosition.lean)先固定一个参数点的位置，再积分切线得到[全曲线的位置极限](BernoulliFlow/PositionLimit.lean)。最后将 [Frenet 公式](../LengthGrowth/Smoothing/FrenetLimit.lean)用于各阶导数。

## Lean 核验

在本目录用 Lean 4.33.1 运行 `lake build BernoulliFlow`。本次编译新增的 21 个证明模块、[公理检查](BernoulliFlow/OrientationAudit.lean)和项目入口，依赖图共 500 个模块。公理检查覆盖 `BernoulliFlow.Evolution` 的 510 个声明，其中 435 个定理，包含前一阶段的收缩证明。所用公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。
