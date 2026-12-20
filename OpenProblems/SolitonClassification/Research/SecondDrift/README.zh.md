# 二阶校正、六个系数与周期积分

[二阶平均](../../SolitonClassification/Limits/ResidualMean.lean) · [真实轨道导数](../../SolitonClassification/Limits/ExactSupportRule.lean) · [周期约束](../../SolitonClassification/Limits/SupportConstraint.lean) · [核验记录](verification.json)

这里补上[椭圆极限文稿](../HighStress/EllipticLimits.tex)第五节公式 (5) 至 (8) 的推导。[角度积分](../Oscillator/README.zh.md)中使用的六个系数已全部从振子方程推出。复核这些系数不需要运行原稿的 Python 程序。

## 为什么要用校正量

令 $H$ 为峰值应力，$w$ 为相对应力，$\varepsilon=1/H$。用 $\psi$ 表示应力方向相对起点的转角，$x,y$ 为力在应力标架下的两个无量纲分量。在纯膨胀归一化下，用

$$
f_0=3\gamma+(x+iy)^2
$$

描述椭圆的方向和轴差。未经校正时，快相位的振荡会遮住两个周期端点之间很小的变化。先加一个关于 $x,y$ 的[一次校正](../../SolitonClassification/Limits/FirstCorrection.lean)，再加一个[二次校正](../../SolitonClassification/Limits/QuadraticPrimitive.lean)，得到

$$
\mathcal C=e^{2i\psi}\left(wf_0+\varepsilon f_1+\frac{\varepsilon^2}{w}f_2\right).
$$

两次校正的相位平均均为零。Lean 把复数的实部和虚部分开存放。在 $x=0$ 且相位为半周期整数倍的[反射截面](../../SolitonClassification/Limits/RealEndpoint.lean)上，括号内的量为实数。

## 六个系数怎样算出

把 $f_1$ 代入快慢方程，余下的源项只含 $1,x^2,xy,y^2$。实部和虚部共有[八个系数函数](../../SolitonClassification/Limits/QuadraticSource.lean)。[识别这些函数](../../SolitonClassification/Limits/QuadraticIdentification.lean)只用到振子能量恒等式。波峰反射与平移半个周期给出两组奇偶性，保证全部系数的平均为零，因此可以取周期原函数得到 $f_2$。

再次求导后，用[四个辅助原函数](../../SolitonClassification/Limits/AdjointDerivatives.lean)分部积分，消去 $f_2$。剩下的平均都是已知函数的乘积。令 $G=UU'$、$u=U^2/2$、$r'=u-\gamma$，只需算出与 $r,G,U,Uu$ 相乘的[四行平均值](../../SolitonClassification/Limits/PhaseMatrix.lean)。[代入并合并](../../SolitonClassification/Limits/CubicEvaluation.lean)得到

$$
\langle\mathcal S\rangle
=x(A_1+A_2x^2+A_3y^2)+iy(B_1+B_2x^2+B_3y^2).
$$

| $j$ | $A_j$ | $B_j$ |
| --- | --- | --- |
| 1 | $-4h/3-2\gamma+58\gamma^3/15$ | $-\gamma/3-3\gamma^3$ |
| 2 | $1/3+9\gamma^2/5$ | $2/9-12\gamma^2/5$ |
| 3 | $5/18+9\gamma^2/10$ | $1/6-43\gamma^2/30$ |

这里 $h=\langle r^2\rangle$，$\mathcal S$ 表示取平均之前的二阶余项。

## 在实际轨道上的含义

取慢弧长 $\tau=s/\sqrt H$。纯膨胀时有精确等式

$$
\frac{d\mathcal C}{d\tau}=
\frac{\varepsilon^2}{w^{3/2}}e^{2i\psi}\mathcal S .
$$

在旋转系数 $b$ 非零的情形，[额外项](../../SolitonClassification/Limits/OrderCancellation.lean)由两个分量 $(a-1)u+bU'$ 和 $-(a-1)U'+bu$ 线性给出。这个推导适用于具有全局正速度相位坐标的周期支撑。给定正的相对应力下界，峰值应力充分大时[该坐标存在](../../SolitonClassification/Limits/CircuitChart.lean)。

若一个支撑周期的切向总转角属于 $\pi\mathbb Z$，则 $\mathcal C$ [精确回到初值](../../SolitonClassification/Limits/SquareReturn.lean)。纯膨胀情形下，$e^{2i\psi}\mathcal S/w^{3/2}$ 在该周期上的积分等于零。带旋转时，其积分等于归一化后额外项积分的相反数。[单位周期的指数误差和慢变量收敛时的极限积分](../MixedFlux/README.zh.md)已另行核验。新的闭合族仍需构造。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.DriftAudit`。本组 39 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 669 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/DriftAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 3870 个声明，其中 2973 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
