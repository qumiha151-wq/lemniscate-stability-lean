# 比较步与物理时间

[原稿第 3 节](../../../Research/PhaseHulls/StrictPhaseHulls.md) · [角度步的误差](../../PhaseHullFlow/ComparisonJump.lean) · [合并估计](../../PhaseHullFlow/ComparisonStep.lean) · [时间积分因子](../../PhaseHullFlow/ComparisonClock.lean)

物理时间从 $t$ 退至 $s<t$，用系数 $A$ 将比较角 $f$ 更新为 $g$。记 $\delta=t-s$，$\Delta N=\int_s^t D$，$\mathcal D_A(f)=\int A|f'|^2$。

`Relative.Track.travel` 给出实际切向在两时刻的平方距离上界 $96\Delta N$。`Relative.Track.shift` 用此估计把角度的一阶项移回起始切片，与 `Relative.angular_jump` 中的同一项相消。剩余的角度差平方项由隐式步的能量损失控制。

`Relative.Track.step_bound` 对足够小的步长给出
$$
E(s,g)+\epsilon\mathcal D_A(g)
\le (1+C\Delta N)\big[E(t,f)+\epsilon\mathcal D_A(f)\big]
 +\eta\Delta N+\int_s^t J.
$$
其中 $J$ 控制扩散系数的近似误差，$\epsilon,\eta$ 可任意小，步长要求随之改变。这里的 $J$ 是时间函数，区别于显式半径公式中的常数。

`Relative.Allowance.merge` 采用积分因子 $\exp(CN)$ 消去每步的增长系数。`Relative.across` 证明两端点之间可以用任意细的正则时间步逐步传递结论。

## 复核

在 [PhaseHulls](../../lakefile.lean) 运行 `lake build PhaseHullFlow.ComparisonClockAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 413 个模块，未变动的依赖按哈希复用。[公理检查](../../PhaseHullFlow/ComparisonClockAudit.lean)覆盖本次导入的 `MigrationGeometry.PhaseHulls` 中 1222 个声明，其中 894 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
