# 有界转角公式与最小应力的反推

[英文稿第七节](../HighStress/EllipticLimits.tex)的必要条件现在可以只用曲线上的观测量表述。以下是[统一估计](../../SolitonClassification/Limits/BoundedAngleLaw.lean)和三个反推结论。它们允许混合旋转和膨胀，也适用于负转角。

## 输入和公式

设 $H$ 为峰值应力，$m$ 为最小应力与峰值之比，$u$ 为按 $\sqrt H$ 缩放的支撑周期。记 $\alpha$ 为该周期内的总转角。固定 $\delta>0$ 和 $B$，假设 $m\ge\delta$，并且 $|\alpha|\le B$ 或 $u\le B$。排除[双拐点支撑族](../AxisChoice/README.zh.md)。

| 量 | 如何获得 |
|---|---|
| $n$ | 离 $\lvert\alpha\rvert/\pi$ 最近的整数。对充分大的 $H$，它唯一且至少为一。 |
| $j$ | 周期内拐点数的一半。[计数证明](../../SolitonClassification/Limits/IntegerReading.lean)容许从任意点出发，也可数所有不同的曲率零点。 |
| $D_{\rm obs}$ | $(j/n)^2\bigl(\lvert\alpha\rvert/(n\pi)-1\bigr)$ |

当 $H\to\infty$，有

$$
|\alpha|-n\pi\to0,\qquad
\frac{jP}{H}-\frac{n\pi(1+m)}{2\omega}\to0,\qquad
D_{\rm obs}-F(\sqrt m)\to0 .
$$

这里 $P$ 为振子周期，$F$ 见[角度函数](../Oscillator/README.zh.md)。[`asymptotic`](../../SolitonClassification/Limits/BoundedAngleLaw.lean)只要求从某项开始满足输入条件。[`total_phase` 和 `waves_infinite`](../../SolitonClassification/Limits/TotalPhase.lean)验证上面的相位差趋于零且 $j\to\infty$。即使 $n$ 或 $m$ 随曲线变化，这些结论仍成立。证明把[以峰值为尺度的转角定理](../RotationLaw/README.zh.md)与[拐点计数极限](../../SolitonClassification/Limits/CountScale.lean)合并，再用紧性排除所有违反统一误差界的子列。

## 从转角反推应力

令 $d_{\min}=\min F$，令 $t_0$ 为唯一的极小点。$t_*$ 是开区间 $(0,1)$ 内使 $F=0$ 的轴比。以下结果在同一组假设下成立。

| 观测结果 | 等价的应力条件 |
|---|---|
| $D_{\rm obs}\to0$ | [$m\to t_*^2$](../../SolitonClassification/Limits/LevelConvergence.lean)。把左边的缩放因子换成 $H^2$ [结论相同](../../SolitonClassification/Limits/WindowRigidity.lean)。 |
| $D_{\rm obs}\to d_{\min}$ | [$m\to t_0^2$](../../SolitonClassification/Limits/InverseWindow.lean)。 |
| $D_{\rm obs}\to d$，其中 $d_{\min}<d<F(1)$ | [$m$ 到两点集合 $\{x^2,y^2\}$ 的距离趋于零](../../SolitonClassification/Limits/WindowRigidity.lean)，其中 $x,y$ 是 $F(t)=d$ 的两个单根。容许在两种比例之间交替。 |

进一步，给定任意 $\varepsilon>0$，对充分大的 $H$，有[定量界](../../SolitonClassification/Limits/MeasuredWindow.lean)

$$
D_{\rm obs}>d_{\min}+K B_1 g(t_0)^2(m-t_0^2)^2-\varepsilon,\qquad
K B_1 g(t_*)|m-t_*^2|<|D_{\rm obs}|+\varepsilon .
$$

其中 $g(x)=(1-x^2)/(4x^2)$，$B_1$ 是振子多项式 $Q$ 的斜率，$K=3\pi/(32\gamma)$。证明只需[有理函数的差分分解](../../SolitonClassification/Limits/AxisDistance.lean)和[二次多项式的因式分解](../../SolitonClassification/Limits/LevelDistance.lean)，两个根合并时仍然有效。

这组定理说明给定闭合曲线序列时会观测到什么。反射闭合给出了[达到最低值的序列](../AllRatios/README.zh.md)和[同一转角的两支不同解](../DistinctImages/README.zh.md)。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.BoundedAngleAudit`。本组 18 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 797 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/BoundedAngleAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 4721 个声明，其中 3646 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
