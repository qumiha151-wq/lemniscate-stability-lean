# 角度导数绝对值的一步比较

[原稿第 3.1 节](../../../Research/PhaseHulls/StrictPhaseHulls.md) · [角度方程](../AngularStep/README.zh.md) · [Lean 证明](../../PhaseHullFlow/AngularVariation.lean)

对一步 $g-f=\delta q'$、$q=A g'$ 和非负检验函数 $B$，`Angular.decay_test` 给出
$$
\begin{aligned}
\int B|g'| \le {}& \int B|f'|+\delta\int B''|q|\\
 &+ |B(P)-B(0)|\,|g(0)-f(0)|\\
 &+\delta |B'(P)-B'(0)|\,|q(0)|.
\end{aligned}
$$
保留端点项后，周期高斯核可以先取有限和。常数检验给出 `Angular.decreasing`，即总转向不增加。

令 $H_\epsilon(q)=\sqrt{q^2+\epsilon^2}$。证明用 $BH_\epsilon'(q)$ 检验角度增量的空间导数。第一次分部积分产生 $-\delta B H_\epsilon''(q)|q'|^2\le0$，第二次将导数移到 $B$ 上。正则化误差由 $\epsilon$ 乘以对这一步固定的常数控制。令 $\epsilon$ 趋于零即可，过程中允许通量为零。

## 复核

在 [PhaseHulls](../../lakefile.lean) 运行 `lake build PhaseHullFlow.AngularVariationAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 397 个模块，未变动的依赖按哈希复用。[公理检查](../../PhaseHullFlow/AngularVariationAudit.lean)覆盖本次导入的 `MigrationGeometry.PhaseHulls` 中 712 个声明，其中 537 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
