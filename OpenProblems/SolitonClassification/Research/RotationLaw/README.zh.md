# 任意支撑周期的二阶转角

这次允许支撑周期内的转角偏离 $\pi$ 的整数倍。曲线可以同时旋转和膨胀，也无需假设反射对称。结论是[英文稿第七节](../HighStress/EllipticLimits.tex)的复数极限公式 (4) 及对应的实数极限。

## 已验证的公式

设 $H$ 为最大应力，$u$ 为按 $\sqrt H$ 缩放的支撑周期，$\alpha$ 为该周期内的切向总转角。取 $H\to\infty$、$u\to L$ 的序列，排除[双拐点支撑族](../AxisChoice/README.zh.md)。假设缩放后的轨道收敛到轴比为 $0<t\le 1$ 的椭圆。令

$$
z=\frac{(1-t^2)^2}{4t^2},\qquad C(t)=\frac{Q(z)}{4\omega D t^2},
\qquad D=\sqrt{3\gamma}.
$$

这里 $Q$ 是[振子矩确定的一次多项式](../Oscillator/README.zh.md)。[主定理 `rotation_law`](../../SolitonClassification/Limits/RotationLaw.lean) 给出正整数 $k$ 与取向 $\sigma=\pm1$。记 $\alpha_0=\sigma k\pi$，则

$$
\alpha\to\alpha_0,\qquad
H^2\left(\frac{|\alpha|}{k\pi}-1\right)\longrightarrow C(t),
\qquad
H^2(e^{2i\alpha}-1)\longrightarrow 2i\alpha_0 C(t).
$$

[相位坐标的存在与应力下界](../../SolitonClassification/Limits/AutomaticCharts.lean)从极限假设推出。无需对收敛到椭圆的速度作假设。

## 分母消失时如何处理

在 $t<1$ 时，用[精确积分](../../SolitonClassification/Limits/AngularFlux.lean)除以初始校正量。后者趋于 $3\gamma(1-t^2)>0$。[误差估计](../../SolitonClassification/Limits/FactorLimit.lean)涵盖旋转项。[坐标方向](../../SolitonClassification/Limits/SignedWinding.lean)保证积分中的符号与[真实绕行方向](../../SolitonClassification/Limits/SignedAngleLimit.lean)一致。由此求出[二阶系数](../../SolitonClassification/Limits/EccentricMultiplier.lean)。

在 $t=1$ 时，初始校正量趋于零。对同一轨道选相邻两次振荡为起点，[两条精确等式](../../SolitonClassification/Limits/AngularSample.lean)具有同一个转角因子。取差并按状态差归一化，令 $q^2=3\gamma$，$V$ 表示线性化方程中随角度一同转动的复数分量。两部分的极限分别为

| 归一化的差 | 极限 |
|---|---|
| [被积函数的积分](../../SolitonClassification/Limits/CircularContrast.lean) | $LQ(0)V$ |
| [初始校正量](../../SolitonClassification/Limits/AnchorContrast.lean) | $2iqV$，且 $V\ne0$ |

[相除](../../SolitonClassification/Limits/CircularQuotient.lean)后，未知的 $V$ 消去。任意子列都能再取到相同的极限，因此[整列收敛](../../SolitonClassification/Limits/CircularLaw.lean)。最后利用 $\sin x=x\,\mathrm{sinc}(x)$ 恢复[实数转角](../../SolitonClassification/Limits/AngularScale.lean)和[完整的复数极限](../../SolitonClassification/Limits/ComplexRotation.lean)。即使某些项恰好有 $\alpha=\alpha_0$，恒等式仍成立。

这里的极限以最大应力为尺度。[拐点数归一化的公式及反推](../BoundedAngle/README.zh.md)进一步消去了收敛子列的假设。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.RotationLawAudit`。本组 27 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 780 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/RotationLawAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 4596 个声明，其中 3543 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
