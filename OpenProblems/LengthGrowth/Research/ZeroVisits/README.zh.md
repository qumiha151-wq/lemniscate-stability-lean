# 从允许跳跃的位置恢复应力

[原稿第 1 节](../LongChords/PhaseThroughZeros.md) · [零点集](../../LengthGrowth/LongChords/ZeroLocus.lean) · [密度](../../LengthGrowth/LongChords/ZeroDensity.lean) · [切片与权重](../../LengthGrowth/LongChords/ZeroVisits.lean)

`Column.inverse` 由 $e\le S$ 和 $g(e+\epsilon^2)=m$ 控制 $1/(S+\epsilon^2)$ 的积分。Fatou 引理在非负扩展实数中保留了零处的无穷大。`Column.positive` 由此给出极限应力几乎处处非零。

`Trace.canon` 可在每个时刻取 BV 曲线的右极限，不改变空间原函数。`Column.derivative` 和 `Visit.identify` 在正应力开集给出式 (5)。`Regular.invert` 在这个开集上用导数反解应力。`Regular.unique` 通过连续性使应力在整条周期线上唯一。

`Visit.convergence` 适用于任意收敛到某一时刻、切片耗散一致有界的时刻序列。`Visit.local_position` 允许空间点同时移动到正应力点。`Limit.weighted` 给出强可测的空间连续函数族、物理时钟前进处几乎处处的正则切片及式 (6) 的加权收敛。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroVisitsAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 377 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroVisitsAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 539 个声明，其中 382 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
