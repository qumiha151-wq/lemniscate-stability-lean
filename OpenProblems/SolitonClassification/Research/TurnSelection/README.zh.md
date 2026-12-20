# 精确端点角和两支解

在[第一个反射条件](../FirstShooting/README.zh.md)确定的弧段上，记 $\alpha_j(t)=2\psi_{\rm end}$。这一步解决[文稿](../HighStress/EllipticLimits.tex)第 5 节的第二个端点方程，并推出第 6 节的局部转角展开。紧区间上的统一性见[共同解族与各阶导数](../CompactBranch/README.zh.md)。

| 结论 | Lean 入口 |
| --- | --- |
| 对每个 $0<a<1$，在 $a$ 附近的固定闭区间上，$j^2(\alpha_j/\pi-1)$ 连同一阶导数一致趋于 $F(t)$ | [构造](../../SolitonClassification/Reflection/NormalizedFamily.lean) · [一致收敛](../../SolitonClassification/Reflection/TurnExpansion.lean) |
| 若 $F(a)=d$ 且 $F'(a)\ne 0$，对任意 $T_j\to d$，所有充分大的 $j$ 均有 $t_j\to a$ 使 $\alpha_j(t_j)=\pi(1+T_j/j^2)$ | [求根与局部唯一性](../../SolitonClassification/Reflection/SecondShooting.lean) · [真实弧段](../../SolitonClassification/Reflection/RealizedTurns.lean) |
| 取 $T_j=0$，在选定轴比 $t_*$ 附近得到 $\psi_{\rm end}=\pi/2$。取 $d_{\min}<d<F(1)$，得到两族精确同角、端点应力不同的弧段 | [right_angle 与 two_readings](../../SolitonClassification/Reflection/PrescribedHeading.lean) |

这里 $F$ 是[轴比的显式函数](../../SolitonClassification/Limits/EllipseConstants.lean)，最小值与双根区间见[二次式分析](../../SolitonClassification/Limits/AngleWindow.lean)。

## 如何避免二阶小量相除

令 $R_j$ 为端点处修正复平方在随动坐标中的实部。由[物理方程](../../SolitonClassification/Reflection/FlightRules.lean)和[精确恒等式](../../SolitonClassification/Reflection/EndpointIdentity.lean)，弧段的第五个积分变量满足

$$
\sin\alpha_j\,R_j=\varepsilon_j^2 J_j.
$$

有限下标时恒等式已经成立。用 $\operatorname{sinc}(x)=\sin(x)/x$ 在零点的[光滑延拓](../../SolitonClassification/Reflection/RegularSine.lean)得到

$$
j^2(\alpha_j/\pi-1)
=\frac{(2H_j/P)^2 J_j}{\pi\,\operatorname{sinc}(\alpha_j-\pi)(-R_j)}.
$$

端点振子取值可随奇偶性交替。提取一个相位长度的倒数后，[取值算子](../../SolitonClassification/Reflection/DampedReading.lean)连续，而 [ $R_j$ 的极限](../../SolitonClassification/Reflection/RealEndSeries.lean)为 $-3\gamma(1-t^2)$。因此[分母的极限严格为正](../../SolitonClassification/Reflection/AngularNormalization.lean)，可直接对参数求导。

本页的角度是端点方向的两倍。[全局反射](../GlobalReflection/README.zh.md)给出整个实轴上的相位方程解，并取到两支共同的既约有理角。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Reflection.TurnSelectionAudit`。本组 17 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 872 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Reflection/TurnSelectionAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Reflection` 中 403 个声明，其中 309 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
