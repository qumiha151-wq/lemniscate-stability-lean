# 无穷多个原始旋转解

[`infinitely_many`](../../SolitonClassification/Spiral/InfiniteFamily.lean) · [旋转解的分步证明](../RotatingFamily/README.zh.md)

存在一列光滑、闭合、总转数为零的自由弹性膨胀解，膨胀系数为 1，正旋转系数严格递减至零。每条曲线在最小正周期内恰好两次经过中心，两条切线横截相交。它们满足[应力、长度、交角与旋转的极限公式](../SharpRotation/README.zh.md)。

## 为什么不会多次穿过中心

[局部单调性](../../SolitonClassification/Spiral/MonotoneProjection.lean)　用快速时间，记 `a=R⁻⁴`，`b` 为旋转系数，`X,Y` 为变换后的位置在应力标架中的坐标，`w` 为快速应力模，`p` 为变换后位置的法向分量。沿应力方向投影原位置，乘以常数 `1+b²` 后得到

$$ \eta=X+bY,\qquad
   \dot\eta=\frac{U^2}{2}\left[a(1+b^2)-\frac{p(Y-bX)}{w}\right]. $$

当 `2(X²+Y²)<aw` 且 `|b|≤1` 时，括号内严格为正。即使 `U` 在某些点为零，`η` 也严格增加。否则它在某个非退化区间恒定，导致曲率及其导数在该区间内同时为零，与应力严格为正矛盾。

[从局部到全周期](../../SolitonClassification/Spiral/FirstCrossing.lean)　出发段不再经过中心。回返段的位置一致逼近沿直线匀速返回的运动。若有两次经过中心，则其间整段都在上述单调区域内。两次经过中心都要求 `η=0`，故不可能。于是目标回返就是首次回返，中心对称延拓给出最小正周期。

## 如何区分这些曲线

取旋转系数严格递减的子列。若两条不同曲线的相似像有无穷多个公共点，[重叠刚性](../../SolitonClassification/Spiral/RotatingReturn.lean)迫使它们的旋转系数绝对值相等。因此，任意两个不同成员在任意相似变换下至多有有限个公共点。这一步不依赖拐点的精确个数。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Spiral.InfiniteFamilyAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1527 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Spiral/InfiniteFamilyAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Spiral` 中 1386 个声明，其中 1038 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
