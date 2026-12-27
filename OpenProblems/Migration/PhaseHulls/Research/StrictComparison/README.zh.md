# 严格比较的对数积分证明

[原稿第 4.2 节](../../../Research/PhaseHulls/StrictPhaseHulls.md) · [接触时的振幅](../../PhaseHullFlow/ContactCost.lean) · [对数积分求导](../../PhaseHullFlow/LogProduction.lean) · [严格比较](../../PhaseHullFlow/StrictComparison.lean)

`MigrationGeometry.PhaseHulls.Law.strict` 的结论是，若 $s<t$ 是正则时刻且 $X(t,\cdot)\le k$，则 $X(s,\cdot)<k$ 处处成立。假设沿用[弱比较原理](../WeakComparison/README.zh.md)。这个证明只用周期上的积分，避免了原稿中的局部柱体估计和多步传播。

若早时刻达到 $k$，则由两个符号的弱比较和早时刻的非常值性，存在 $d>0$，使每个中间正则切片都有一个点达到 $k$，另一个点不超过 $k-d$。取 $\epsilon=d e^{-R}$，$R>0$。令

$$
F=-\log(k+\epsilon-X), \qquad J=\int_0^P F\,da.
$$

每个这样的切片上 $F$ 的振幅至少为 $R$，从而 $\int F_a^2\ge R^2/P$。由 `log_day` 及 `Law.production`，$J$ 有绝对连续代表，且几乎处处满足

$$
J'\ge \frac{\beta}{2}\left(c^2\int F_a^2-\int W_a^2\right).
$$

这里 $c$ 是 $W$ 的正下界。取任意两个固定的中间正则时刻。时间积分给出 $J$ 增量关于 $R$ 的二次下界，端点处 $|X|\le M$ 却给出上界 $P(R+\log(k+d+M)-\log d)$，矛盾。

该定理只对满足 `Law` 的正则时刻作断言。实际投影的假设和端点延拓需另行核实。

## 复核

在 [PhaseHulls](../../lakefile.lean) 运行 `lake build PhaseHullFlow.StrictComparisonAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 375 个模块，未变动的依赖按哈希复用。[公理检查](../../PhaseHullFlow/StrictComparisonAudit.lean)覆盖本次导入的 `MigrationGeometry.PhaseHulls` 中 162 个声明，其中 125 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
