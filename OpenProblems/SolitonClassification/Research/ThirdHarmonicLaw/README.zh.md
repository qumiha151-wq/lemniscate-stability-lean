# 三次校正与复能量的整周期公式

在[旋转外力校正](../RotatingForce/README.zh.md)之后，将二阶振荡项 $S_2$ 的平均值记为 $M$，取 $M-S_2$ 的零均值周期原函数 $F_3$。令

$$
\mathcal E=E_*+DP\frac{\varepsilon^3}{w^2}F_3,\qquad h=1+|x|+|y|.
$$

[`energy_law`](../../SolitonClassification/Gap/UniformRemainder.lean) 同时断言

$$
\begin{aligned}
\mathcal E(\ell)&=e^{2i\alpha}\mathcal E(0),\\
\mathcal E'&=\sigma DP\frac{\varepsilon^2}{w}(M+\mathcal R),\\
|\mathcal R|&\le C\left(|b|h+\frac{\varepsilon}{w}h^4\right).
\end{aligned}
$$

常数 $C$ 与周期支撑和参数点无关。$\ell$ 为支撑周期，$\alpha$ 为该周期的转角。导数公式没有假定转角是 $\pi$ 的整数倍。

## 为什么只需四次增长界

[`Degree`](../../SolitonClassification/Gap/WaveDegree.lean) 将慢系数与固定周期函数的乘积分次处理。[`Degree.transport`](../../SolitonClassification/Gap/SlowTransport.lean) 对任意次数 $n$ 证明，周期原函数仍受 $h^n$ 控制，剥离快相位导数后，剩余导数受 $h^{n+1}$ 控制。

实部和虚部的二阶振荡项都[至多三次](../../SolitonClassification/Gap/CubicWaves.lean)。因此同一条求导规则同时给出[三次校正](../../SolitonClassification/Gap/ThirdHarmonic.lean)和[四次误差界](../../SolitonClassification/Gap/CorrectedComplex.lean)。[周期返回公式](../../SolitonClassification/Gap/EnergyReturn.lean)使用校正量本身的周期性。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Gap.ThirdHarmonicLawAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1743 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Gap/ThirdHarmonicLawAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Gap` 中 1068 个声明，其中 813 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
