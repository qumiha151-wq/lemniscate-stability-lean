# 相切极限下的局部交点

把两支写成 $(X_f(a),Y_f(a))$ 和 $(-X_g(b),Y_g(b))$。在同一小区间内，两支的 $Y$ 坐标都沿参数递增。参数反向已经包括在这个写法里。

* [`Paired.persist`](../../SolitonClassification/Sheets/CrossingExists.lean) 用单调逆和介值定理证明交点存在。假设两支纵坐标有同一个严格递增极限，横坐标之差的极限严格递增且在内点过零，函数值在移动参数下收敛。
* [`Leading.regular` 和 `Leading.flat`](../../SolitonClassification/Sheets/CrossingStability.lean) 分别处理极限横截与极限相切。在任意小的给定邻域里，都可以选取固定区间，使充分靠后的两支在区间内恰有一个交点，且交点横截。

## 相切时为何仍然唯一

令 $\varepsilon=H^{-1}$。相切点移到零。对两支分别要求

$$c\le Y'\le C,\qquad 6cu^2-C\varepsilon\le X'(u),\qquad |X'(u)|\le C(u^2+\varepsilon).$$

再假设 $H(X_f(0)+X_g(0))$ 趋于非零常数。

[割线估计](../../SolitonClassification/Sheets/QuadraticBounds.lean)把横坐标导数下界转为从 $a$ 出发、另一端任取的割线斜率下界 $ca^2-C\varepsilon$。这是把三次多项式作差后配方得到的。于是只要 $a^2+b^2>2C^2\varepsilon/c^2$，[两条割线的行列式](../../SolitonClassification/Sheets/FoldControl.lean)就有严格符号。

若交点不满足这个不等式，从零点到交点的横坐标改变量之和至多为常数乘 $\varepsilon(|a|+|b|)$，不足以抵消中心位置差。[`Hit.flat`](../../SolitonClassification/Sheets/FlatDeterminant.lean) 因此对每个交点都可用上述行列式。割线两端取不同交点就得到矛盾，取同一点就得到横截性。

这里证明的是一般局部判据。应用于实际轮廓还需核对导数界、极限和[中心位置差](../SignedSeparation/README.zh.md)。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Sheets.GraphCrossingAudit`。本组 13 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1532 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Sheets/GraphCrossingAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Sheets` 中 601 个声明，其中 409 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
