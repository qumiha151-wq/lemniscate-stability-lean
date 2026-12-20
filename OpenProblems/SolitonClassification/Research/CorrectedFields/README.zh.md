# 回程中的二次量和横向偏移

这组恒等式从[已闭合的纯膨胀解](../DiameterTheorem/README.zh.md)出发，处理应力很小的折返点。它们可用于提取整条回程的次阶横向位置。

记归一化位置和应力为 $Y,W$，$r=\sqrt{2|W|}$，$P=W/r$，$h$ 为长度尺度的平方。相位快速振荡时，考虑两个量

$$Q=Y^2+6\gamma P^2,\qquad J=\operatorname{Im}(\bar P Y).$$

前式是复数平方。它的虚部记录横、纵分量的乘积。后式给出有符号的横向偏移。

## 精确消去快速振荡

[切向原函数](../../SolitonClassification/Transverse/TangentPrimitive.lean)使用振子相位的有界周期原函数。[应力原函数](../../SolitonClassification/Transverse/ForcePrimitive.lean)只用法向和切向支撑坐标。代回 $Q,J$ 的导数得到[二次量的修正](../../SolitonClassification/Transverse/EllipseTensor.lean)和[横向量的修正](../../SolitonClassification/Transverse/AreaPrimitive.lean)。

[`Trip.tensorC_d` 与 `Trip.crossC_d`](../../SolitonClassification/Transverse/CorrectedPair.lean) 是逐点等式。它们给出

$$\left(hQ-\frac{U}{r}\right)'=\frac{E}{r^3},\qquad
\left(hJ-\frac{V}{r^2}\right)'=\frac{F}{r^4}.$$

这里 $U,V,E,F$ 由上面的两个原函数和支撑坐标显式给出。积分估计还要控制这些分子和应力下界。

## 接续证明

[积分估计](../IntegratedFields/README.zh.md)控制分子并把两条公式积分到折返点。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Transverse.CorrectedFieldsAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1343 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Transverse/CorrectedFieldsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 1434 个声明，其中 1031 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
