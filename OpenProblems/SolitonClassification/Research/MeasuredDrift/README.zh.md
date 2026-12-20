# 实际复能量的归一化漂移

沿用[极限圆](../AngularDriftLaw/README.zh.md)中的 $k,U,A,B$，取[三次校正](../ThirdHarmonicLaw/README.zh.md)得到的复能量 $\mathcal E$。写

$$
\lambda=\frac{\varepsilon^2}{\nu^4},\quad
\mathcal E'=U'\lambda V,\qquad
\Delta=i\frac{\beta k^4}{8},\qquad
\beta=\frac{23}{36}-\frac74\gamma^2>0 .
$$

设 $\Phi$ 为[四次矩的周期校正函数](../../SolitonClassification/Gap/CircleMoment.lean)。[`Aligned.projected`](../../SolitonClassification/Gap/MeasuredDefect.lean) 给出全周期一致估计

$$
\overline{\mathcal E(t)}V(t)-\frac{d}{dU}\Phi(A(t),B(t))+\Delta=o(1).
$$

## 最小应力处的估计

- [实际能量主项](../../SolitonClassification/Gap/CoreLimit.lean)与极限圆上使用的复数相同，模长趋于 $k^2$。
- 写 $U'=\sigma v_U$。归一化导数中的实乘子 $\kappa=\nu^4/(wv_U)$ 满足[统一界](../../SolitonClassification/Gap/BoundedMultiplier.lean) $|\kappa|h^3\le C$。因此三次校正后[剩余误差趋于零](../../SolitonClassification/Gap/AngularTail.lean)。
- [`Spot.localForce`](../../SolitonClassification/Gap/AngularForceLimit.lean) 给出消去相位后的角导数极限。再应用[四次矩恒等式](../../SolitonClassification/Gap/ObservedFlux.lean)，就得到开头的式子。

这里的投影使用随点变化的 $\mathcal E(t)$。[整周期比较](../StressGapLaw/README.zh.md)控制了 $\mathcal E(t)-\mathcal E(0)$ 并给出转角偏差。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Gap.MeasuredDriftAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1752 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Gap/MeasuredDriftAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Gap` 中 1138 个声明，其中 876 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
