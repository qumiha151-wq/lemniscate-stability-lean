# 带旋转的周期积分与局部平均

本组把[真实支撑周期上的精确约束](../SecondDrift/README.zh.md)传递到极限。记 $H$ 为峰值应力，$w$ 为应力与峰值之比，$m=1/\sqrt w$ 为慢时钟的速度。$\mathcal S_2$ 表示校正后仍依赖快速相位的复残差，$\mathcal S$ 是它在一个振子周期上的平均，六个系数已由 [`second_mean`](../../SolitonClassification/Limits/ResidualMean.lean) 核验。

## 与周期长度无关的估计

给定 $\delta>0$，若 $\min w\ge\delta$ 且 $H$ 充分大，则对每个总转角在 $\pi\mathbb Z$ 内的支撑周期 $u$ 都有

$$
\frac1u\left|\int_0^u \frac{m}{w}\,e^{2i\psi}\mathcal S_2\,d\tau\right|
\le C_\delta e^{-c_\delta H}.
$$

- [`per_unit`](../../SolitonClassification/Limits/ExponentialConstraint.lean) 同时给出相位坐标的存在性。估计不限制重复次数、转角大小或周期长度。
- [两个方向上的误差](../../SolitonClassification/Limits/ForceSize.lean)都不超过 $2|b|$。[局部线性估计](../../SolitonClassification/Limits/ErrorEnvelope.lean)和[实际轨道的统一界](../../SolitonClassification/Limits/FluxEnvelope.lean)把额外项控制在 $K_\delta H^2|b|$ 以内。[吸收平方因子](../../SolitonClassification/Limits/ExponentialError.lean)时使用了[旋转率的指数衰减](../PitchLimit/README.zh.md)。
- 纯膨胀时，左端对每个这样的周期都[精确为零](../../SolitonClassification/Limits/SupportConstraint.lean)。

## 在移动区间上取平均

[`Rapid.average`](../../SolitonClassification/Limits/AveragingLimit.lean) 和[复数版本](../../SolitonClassification/Limits/ComplexAverage.lean)只使用局部条件。在每个固定的 $x$，允许选择自己的比例 $\kappa_n(x)\to0$，要求当 $n\to\infty,\ y\to x$ 时有

$$
\kappa_n(x)\theta'_n(y)\to1,\qquad
v_n(y)-F_x(\theta_n(y))\to0.
$$

$F_x$ 是快速相位上的连续周期函数。对连续的被积函数、连续的平均值和任意 $s_n\to s,\ t_n\to t$，得到

$$
\int_{s_n}^{t_n}v_n(y)\,dy\longrightarrow
\int_s^t\overline{F_y}\,dy.
$$

证明在 $x$ 附近固定一个周期原函数，求导后抵消振荡。原函数乘以 $\kappa_n(x)$ 后趋于零。[局部估计](../../SolitonClassification/Limits/FrozenPrimitive.lean)通过[有限分段](../../SolitonClassification/Limits/LocalIncrements.lean)拼接，适用于变速相位、移动端点和退化区间。无需对 $F_x$ 关于 $x$ 求导。

[`Rapid.contrast`](../../SolitonClassification/Limits/AveragedContrast.lean)进一步处理共用同一快速相位的两条慢轨道。若二者都趋于 $z$，且 $k_n(u_n-v_n)\to d$，则对严格可微的周期观测量 $f$，放大后的积分差趋于 $Df(z)d$ 的相位平均的积分。对间距没有正下界要求。这里使用的收敛均为局部一致收敛，具体条件见定理。

## 对应力方程的应用

[`Approach.rapid`](../../SolitonClassification/Limits/SlowData.lean)从相位方程推出上述时钟条件。若慢变量 $x,y,w,e^{2i\psi},m$ 局部一致收敛，且极限 $w,m>0$，则[`drift_limit`](../../SolitonClassification/Limits/IntegratedDrift.lean)将残差换为三次多项式。

- [纯膨胀弧](../../SolitonClassification/Limits/ScaledChange.lean)上的校正量增量除以 $\varepsilon^2$ 后，收敛到相应的平均积分，无需闭合。
- [混合旋转支撑](../../SolitonClassification/Limits/ClosedDrift.lean)满足上述应力下界和转角条件、$H\to\infty$ 且 $u\to T$ 有限时，具有上述慢变量极限的每条子列都满足

$$
\int_0^T \frac{m}{w}e^{2i\psi}\mathcal S(x,y)\,d\tau=0.
$$

这里的结论以慢变量收敛为条件。[实际曲线的非圆极限轴比](../Eccentric/README.zh.md)已由此推出。[圆形极限的判别](../AxisChoice/README.zh.md)也已完成。选定轴比的闭曲线构造还需单独论证。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.MixedFluxAudit`。本组 25 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 693 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/MixedFluxAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 4037 个声明，其中 3090 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
