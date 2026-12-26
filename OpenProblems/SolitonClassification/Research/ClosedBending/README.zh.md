# 闭周期内的比较弧

[余项索引](../Remainders/README.zh.md) · [长度](../../SolitonClassification/Remainders/ClosedArc.lean) · [弯曲能](../../SolitonClassification/Remainders/ClosedBending.lean)

`uniform_lap` 为所有充分大的最大应力选出能放在单个闭周期内的弧。这里用已有的旋转衰减率和最短周期下界。模型的半周期时间上界减去直径，严格小于最短周期的极限常数。若比较弧长于一个周期，端点间的距离将小于弦长下界。

* `Lap.length` 将比较弧的一次矩与补弧的长度相加。
* `Span.stress` 在两侧分别进行换元，得到应力积分与三次矩的精确关系。
* `Lap.bending` 对比较弧使用 `arc_estimates` 给出的区间估计，余下部分只用弯曲能非负。误差系数因而与整个闭周期的长度无关。

这里所有量都按最大应力归一化。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Remainders.ClosedBendingAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1588 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Remainders/ClosedBendingAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Remainders` 中 131 个声明，其中 100 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
