# 全周期的极限路径和向量应力

[`Series.full_path`](../../SolitonClassification/Ray/DiameterConvergence.lean) 同时给出位置与应力的一致极限。记 $D$ 为[长度尺度](../TripLimits/README.zh.md)，$h$ 为半周期，$\tau$ 为回程抵达反射点的时间。取 $u\in[-1,1]$，用实轴表示极限直径。

| 弧段 | 物理弧长 $s$ | $X(s)/D$ 的极限 | $S(s)/D^2$ 的极限 |
|---|---|---|---|
| 去程 | $Du$ | $u$ | $0$ |
| 回程 | $h+D\tau u$ | $-u$ | $-(1-u^2)/(3\gamma)$ |

[两个弧段](../../SolitonClassification/Ray/DiameterArcs.lean)按周期首尾相接，合计弧长 $2D+2D\tau$ 正好是最小周期。去程从负弧长处起算。按 $s/D$ 计，极限速度分别为 $1$ 和 $\gamma$，因为 $\tau\to1/\gamma$。

## 证明

回程的取样时间随曲线改变。[移动点极限](../../SolitonClassification/Ray/ReturnSample.lean)先处理任意收敛的取样序列，再用紧性推出一致收敛。反射在位置分量作用为 $z\mapsto-\bar z$，在应力分量作用为 $w\mapsto\bar w$。这个变换保持距离，故半段的一致估计延伸到整段。去程极限应力在长度为 $2$ 的整个区间消失，回程内点则处处非零。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Ray.WholePathAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 451 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Ray/WholePathAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 1231 个声明，其中 870 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
