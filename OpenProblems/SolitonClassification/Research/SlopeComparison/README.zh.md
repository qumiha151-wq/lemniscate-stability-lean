# 径向出发的线性比较解

[`Kernel.positive` 与 `Kernel.dF`](../../SolitonClassification/Spiral/LinearDeparture.lean) · [旋转解的分步证明](../RotatingFamily/README.zh.md)

考虑出发段靠近起点的曲率，除以正旋转系数 `b`。在固定弧长区间内，预期的线性极限满足

$$ h'''(s)=s h(s)-1,\qquad h(0)=h''(0)=0. $$

这里用一个有界解作比较。令

$$ h(s)=\int_0^\infty e^{-x^4/4}\sin(sx)\,dx. $$

所有需要的导数均由相应有限阶矩控制。特别地 `h'(0)>0`。利用权重的导数是 `-x³` 乘以权重，把余弦项分部积分一次，同时得到三阶方程和恒等式

$$ s h(s)=\int_0^\infty x^3 e^{-x^4/4}\bigl(1-\cos(sx)\bigr)\,dx . $$

`s>0` 时被积函数非负，在 `x=π/s` 附近严格为正，故 `h(s)>0`。

## 真实射击解的误差

[`Arc.probe` 和 `Arc.forced`](../../SolitonClassification/Spiral/SlopeComparison.lean)　记 `u=k/b−h`，`v=k'/b−h'`，`f=F/b−h''`，则

$$ u'=v,\qquad v'=f-k^3/(2b),\qquad f'=s u+(k/b)(G-s). $$

若 `|k|` 与 `|G−s|` 都不超过 `M`，后两个方程中的误差绝对值都不超过 `δ=(M³+M²)/b`。当 `|v(0)|≥ε>0` 且 `(δT+δ)T<ε/2` 时，与初始偏差同号的比较给出 `|u(T)|≥εT/2`。这个估计只用微分不等式，允许对任意一个射击根作比较。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Spiral.SlopeComparisonAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1531 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Spiral/SlopeComparisonAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Spiral` 中 1518 个声明，其中 1135 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
