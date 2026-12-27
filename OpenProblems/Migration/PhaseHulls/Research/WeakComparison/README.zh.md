# 投影上界向早时刻传递

[共同圆盘原稿第 4 节](../../../Research/PhaseHulls/StrictPhaseHulls.md) · [权函数](../../PhaseHullFlow/SlopeWeights.lean) · [时间求导](../../PhaseHullFlow/VariationRule.lean) · [比较原理](../../PhaseHullFlow/WeakComparison.lean)

在原稿的物理时间方向，记投影为 $X$，$U=X_a$，$W=r^{-2}$，$\beta=3b>0$。投影方程写成

$$
X_t=-\beta W(WU)_a.
$$

`MigrationGeometry.PhaseHulls.Law.weak` 证明，若两个正则时刻满足 $s\le t$，且 $X(t,\cdot)\le k$，则 $X(s,\cdot)\le k$。这里要求每个正则切片的空间导数连续且不恒为零，系数和速度的可积性条件见 `Law`。

用 $\psi(x)=(x-k)_+^2$ 和 $\phi_\epsilon(u)=\sqrt{\epsilon^2+u^2}$，对 $\int\psi(X)\phi_\epsilon(U)$ 应用[投影检验](../ProjectionTests/README.zh.md)。分部积分后的检验函数为

$$
\psi'(X)(\phi_\epsilon-U\phi_\epsilon')-\psi(X)\phi_\epsilon''U_a.
$$

第一项含有不超过 $\epsilon$ 的因子。第二项与速度相乘后配方，利用 $0\le U^2\phi_\epsilon''\le\epsilon$，在时间积分后得到与 $\epsilon$ 成正比的误差。末时刻的积分为零，故早时刻的 $\int\psi(X)|U|$ 为零。连续性和绝对连续函数的微积分基本定理给出 $\psi(X)$ 恒为零。

这一步直接证明弱比较，替代原稿第 4.1 节在这一结论中的接触集论证。严格包含和物理端点另行核验。

## 复核

在 [PhaseHulls](../../lakefile.lean) 运行 `lake build PhaseHullFlow.WeakComparisonAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 372 个模块，未变动的依赖按哈希复用。[公理检查](../../PhaseHullFlow/WeakComparisonAudit.lean)覆盖本次导入的 `MigrationGeometry.PhaseHulls` 中 129 个声明，其中 98 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
