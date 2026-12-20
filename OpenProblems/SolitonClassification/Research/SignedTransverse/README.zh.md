# 直径极限中的横向位移

[一圈原始曲线族](../DiameterTheorem/README.zh.md)在直径尺度下看不出横向位移。再把横向坐标放大，就能分辨去程与回程，这也决定了弧长质心的位置。

## 位置公式

记 $R$ 为 Lean 中的 `p.z.R`，半个周期为 $R^3(1+t_*)$，$t_*\to 1/\gamma$。取 $0\le u\le1$，令 $h(v)=(2v-\gamma v^2)/3$。在构造时的固定坐标下，[`Series.whole_profile`](../../SolitonClassification/Transverse/TransverseConstant.lean) 与[显式公式](../../SolitonClassification/Transverse/SignedShape.lean)给出两个一致极限

$$
\begin{aligned}
\frac{\operatorname{Im}X(R^3u)}{R}&\longrightarrow 0,\\
\frac{\operatorname{Im}X(R^3(1+t_*u))}{R}
  &\longrightarrow -3\gamma C_{\rm f}\sqrt{h(u/\gamma)}.
\end{aligned}
$$

其中 $C_{\rm f}\le -1/100$。回程右端的极限严格为正。

## 为什么同一个常数适用于所有截面

[小截面引理](../../SolitonClassification/Transverse/SmallSections.lean)让任意两条满足 `Incoming` 的轨道穿过同一截面。[负时间比较](../IncomingCone/README.zh.md)保证交点相同。由微分方程的唯一性，两条轨道只相差时间平移。[`Germ.canonical`](../../SolitonClassification/Transverse/CommonImpact.lean)据此给出常数的存在和唯一性。

## 应力方向

[`Series.vanishing_skew`](../../SolitonClassification/Transverse/StressRay.lean)对任意取点序列给出 $|S+|S||/R^6\to0$，其中把非负实数视为复数。在应力模取最大值的任意点，[`Series.peak_direction`](../../SolitonClassification/Transverse/PeakDirection.lean)进一步给出 $S/\max |S|\to -1$。即使峰值点不唯一，这个极限也相同。

## 质心应用

[单独的质心工程](../../../CentroidEscape/Research/Radial/README.zh.md)对两段极限积分，得到初始质心的渐近系数以及实际流的逃逸定理。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Transverse.SignedTransverseAudit`。本组 8 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1412 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Transverse/SignedTransverseAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 1822 个声明，其中 1350 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
