# 一整周期内所有半波和返回区间

[`primitive_grid`](../../SolitonClassification/Counting/GridThreshold.lean) 将局部定理和全局定位应用到任意固定正转数 $N$、固定相对应力下界 $\delta>0$ 的原始周期轮廓。存在统一的高应力阈值。超过阈值后，可以选取一个起点，把第一参数分成 $2M$ 个半波，第二参数按绕行圈数分成 $N$ 个区间。无需镜面对称，圆形极限也适用。

这时每个半波都满足以下结论。

* [第零区间](../../SolitonClassification/Counting/DiagonalStrip.lean)只有同一参数，因而不产生自交。
* [每个非零区间](../../SolitonClassification/Counting/ExhaustStrip.lean)恰有一个解，且原曲线在两点的切线不平行。每个解的第一参数还满足 $|N\lambda(x)-r|<1/2$，可以恢复余数 $r$。

## 一致性

[`Visit.reduce_hits`](../../SolitonClassification/Counting/HitReduction.lean) 将可能漏计的解送入收敛子列。极限分类和局部唯一性排除了额外的解。[`Survey.rows`](../../SolitonClassification/Counting/AllVisits.lean) 允许第一支所在波数随序列变化，取样时把整个区间平移一整周期，使长段返回定理始终可用。再用[两种起始零点](../../SolitonClassification/Counting/EveryHalfCell.lean)覆盖所有半波。

[`get_launch`](../../SolitonClassification/Counting/StartSurvey.lean) 从峰值应力附近选取初始零点。[`all_turns`](../../SolitonClassification/Counting/TotalClock.lean) 用真实拐点数恢复总慢时间，完成从实际曲线到取样序列的对应。

[几何交点计数](../CollisionCount/README.zh.md)把这些参数对还原到实际曲线，并排除三重点。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Counting.UniformGridAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1607 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Counting/UniformGridAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Sheets.Counting` 中 287 个声明，其中 205 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
