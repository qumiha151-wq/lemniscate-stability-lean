# 两个方向的半径比较

[余项索引](../Remainders/README.zh.md) · [区间延拓](../../SolitonClassification/Remainders/FittedArcs.lean) · [峰值处的混合项](../../SolitonClassification/Remainders/PeakComparison.lean) · [半径上下界](../../SolitonClassification/Remainders/SupportRadiusBounds.lean)

最大应力点与大半径点可以分别作为时钟的右端和左端。选择方向，使未扰动应力的平方模中混合项非负。`rising_arc` 和 `falling_arc` 利用首次接触把比较延伸到指定区间。

从峰值出发时还要去掉截断误差。`peak_pair` 比较距离峰值一个小参数的点，利用实际应力不超过峰值，得到初始混合项的一阶界。

* `Large.lower` 找到一个半径达到所需下界的点。
* `Large.upper` 给出应力超过截断值时的半径上界。

最大半径若出现在小应力区，还需要在附近找到超过截断值的点。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Remainders.SupportRadiusBoundsAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1606 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Remainders/SupportRadiusBoundsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Remainders` 中 652 个声明，其中 503 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
