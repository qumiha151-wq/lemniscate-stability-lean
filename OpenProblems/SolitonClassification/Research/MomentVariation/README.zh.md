# 转角有界时的两个整周期极限

令 $w$ 为应力除以其最大值，$\nu=\sqrt{\min w}$，$\varepsilon=1/H$。对[满足尺度与定向条件的周期支撑序列](../../SolitonClassification/Gap/BoundedTurn.lean)，假设转角一致有界且 $\nu\to0$、$\varepsilon/\nu^3\to0$。这里的定向条件由[尺度假设最终推出](../../SolitonClassification/Gap/NoSignChange.lean)。

任取观测点序列，包括每条曲线最小应力附近的点，原变量满足

$$
w(3\gamma+x^2+y^2)\longrightarrow3\gamma,\qquad
\left|\frac{wy}{\nu}\right|\longrightarrow\sqrt{3\gamma}.
$$

对应 Lean 定理为 [`Regime.energy`](../../SolitonClassification/Gap/RawMass.lean) 和 [`Regime.j_abs`](../../SolitonClassification/Gap/RawImpulse.lean)。

## 如何确定这两个常数

1. 记 $W,X,Y$ 为校正后的量。定义 $L=W(3\gamma+X^2+Y^2)$ 和 $J=WY$。[单侧导数比较](../../SolitonClassification/Gap/OneSidedVariation.lean)利用周期性控制振幅，允许舍去符号固定的旋转项。[整周期估计](../../SolitonClassification/Gap/MomentOscillation.lean)给出 $L$ 和 $J/\nu$ 的振幅都趋于零。
2. [极值比较](../../SolitonClassification/Gap/StationaryLoad.lean)给出 $\max W\to1$、$\min W/\nu^2\to1$，两处的纵向分量都满足 $\sqrt w X\to0$。
3. 最小值处 $J=O(\nu)$，故最大值处 $Y\to0$。[最大值确定 $L$ 的极限](../../SolitonClassification/Gap/MassLimit.lean)。再回到最小值处，用 $(J/\nu)^2=(W/\nu^2)WY^2$ [确定冲量大小](../../SolitonClassification/Gap/ImpulseMagnitude.lean)。

最后撤去校正。冲量误差除以 $\nu$ 后仍趋于零，这一步保证第二个极限在低应力区也有效。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Gap.MomentVariationAudit`。本组 14 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1707 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Gap/MomentVariationAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Gap` 中 685 个声明，其中 534 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
