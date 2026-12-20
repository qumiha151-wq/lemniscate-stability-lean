# 两条同计数曲线的图像不等价

[distinct_twins](../../SolitonClassification/Reflection/DistinctTwins.lean)给出比转数和拐点数不能决定形状更强的结论。

对每个 $d_{\min}<d<F(1)$ 及每个充分大的 $j$，存在两条闭合纯膨胀子。它们在首次闭合时的转数都是 $(q_j-1)/2$，简单拐点数都是 $2jq_j$。两条曲线的最小应力比不同。**对其中一条做任意平面相似变换后，它和另一条至多有有限个公共点。**

这里的变换包括平移、旋转、非零缩放和镜像。结论直接作用于平面中的点集，换参数、反向走或增加重复覆盖都不影响它。有限个公共点仍可能存在。

## 几何不变量

设 $k$ 是有符号曲率，$H$ 是应力最大值。定义归一化应力的值域

$$
\mathcal S=\left\{\frac{\sqrt{k(s)^4/4+k'(s)^2}}{H}:s\in\mathbb R\right\}.
$$

1. 仓库的[解析弧段定理](../../SolitonClassification/ArcSimilarArcs.lean)把相似的图像联系到有符号曲率。这里[验证其适用条件](../../SolitonClassification/Reflection/ImageRates.lean)，允许自交的闭曲线。
2. 若两条曲线的曲率满足 $k_2(s)=\pm r\,k_1(b+rs)$，则应力和峰值都乘以 $r^2$。由[这个恒等式](../../SolitonClassification/Reflection/StressHomogeneity.lean)和仿射换参的满射性可知，[整个值域及其最小值](../../SolitonClassification/Reflection/IntrinsicMinimum.lean)都是相似不变量。
3. 两条周期解析浸入若有无穷多个公共点，[无限交集定理](../../SolitonClassification/ArcIntersection.lean)会给出重合的解析延拓。因此[不同的最小应力比排除无穷交集](../../SolitonClassification/Reflection/FiniteOverlap.lean)。将其用于[同计数双支](../FirstReturn/README.zh.md)就得到上述结论。

该判别适用于分类项目中的任意两条 `Profile`，不依赖高频近似。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Reflection.DistinctImagesAudit`。本组 6 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1174 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Reflection/DistinctImagesAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Reflection.Images` 中 12 个声明，其中 10 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
