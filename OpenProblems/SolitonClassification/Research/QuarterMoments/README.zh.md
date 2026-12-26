# 共同截面和三个完整积分

[余项索引](../Remainders/README.zh.md) · [截面延拓](../../SolitonClassification/Remainders/QuarterExtension.lean) · [积分与弦长](../../SolitonClassification/Remainders/QuarterMoments.lean)

在峰值两侧使用同一个截面。横向分量小的时候，在截面以外省掉的模型积分只有二阶大小。横向分量大的时候，由应力下界排除提前触及截止值的可能，可以把两侧的时钟一直延伸到四分之一周期。

* `Span.moments` 对一次、二次、三次幂给出包含整个模型区间的下界。
* `Span.displacement` 用两侧端点在峰值方向上的投影，控制峰值弧的弦长。在回到原坐标时保留两侧相反的定向。

这里的比较还没有使用闭合条件。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Remainders.QuarterMomentsAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1586 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Remainders/QuarterMomentsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Remainders` 中 92 个声明，其中 71 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
