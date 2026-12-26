# 旋转膨胀解达到对数下界

[`Departure.rotating_length`](../../SolitonClassification/Excess/RadialEstimate.lean) · [构造](../RotatingFamily/README.zh.md) · [证明索引](../LengthExcess/README.zh.md)

对已构造的任一 `Spiral.Family`，在膨胀系数为 1 的归一化下，记 $L$ 为所构造的周期，$A^2$ 为最大应力。Lean 证明

$$
 \frac{(L-\Lambda_* A) A^{1/3}}{\log A}\to\frac{2c_*^2}{3\omega}.
$$

这里用到了[达到条件](../AttainmentCriterion/README.zh.md)，以下是验证该条件的直接办法。

## 径向弧的长度损失

令 $s$ 从穿过中心的点起算，写 $Q=X\cdot T$、$P=X\cdot N$，$\rho=\|X\|$。在径向弧的主要部分 $Q\ge s/2$。利用

$$
 \rho'=Q/\rho,\qquad
 1-\rho'=\frac{P^2}{\rho(\rho+Q)}\le 4(P/s)^2
$$

直接把长度损失化为法向分量的平方。若径向弧长为 $R^3$，则已有的支撑方程给出

$$
 |P|/s\le C\big(R^{-2}+\exp(R(s-R^3)/4)\big).
$$

[指数函数的原函数估计](../../SolitonClassification/Excess/RadialProjection.lean)加上[中心附近的初始段](../../SolitonClassification/Excess/StraightCost.lean)，得到 $R^3-\rho(R^3)=O(1/R)$。这一步避开了累积角度及其对数平方的积分。

## 截点与回程

[中间弧](../../SolitonClassification/Excess/CutPlacement.lean)的应力处处至少为 $A^{2/3}$，两端至多为常数乘 $A^{2/3}$。因此它不经过低应力的起点。它又长于半个周期，必然覆盖半周期处的对称中心。把两侧折回同一半周期后，截点若超出径向弧，构造中的应力下界把超出的长度控制在 $O(1/R)$；若落在径向弧内，弧长减去径向位移只会更小。

由 $R^3/A\to D$，两段误差加在一起仍只有 $O(A^{-1/3})$，除以 $A^{-1/3}\log A$ 后趋零。于是该解族确实达到下界。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Excess.RadialEstimateAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1560 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Excess/RadialEstimateAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Excess` 中 1214 个声明，其中 903 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
