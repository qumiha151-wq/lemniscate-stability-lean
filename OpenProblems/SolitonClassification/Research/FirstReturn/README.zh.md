# 最小周期、嵌入性和同计数双支

这组定理使用原来的 `Profile`。以下结论都针对曲线的**首次闭合**。固定轴比 $a\in(0,1)$，以 $j$ 表示一次支撑返回中的振子周期数，$H$ 为峰值应力。

## 两个存在定理

| 结果 | 结论 |
| --- | --- |
| [选定轴比的嵌入解](../../SolitonClassification/Reflection/SelectedEmbedding.lean) | 对每个充分大的整数 $j$，存在转数一、恰有 $4j$ 个简单拐点的嵌入闭合纯膨胀子。最小支撑周期的转角为 $\pi$，首次闭合需要两个这样的周期。可令 $H\to\infty$，最小应力与最大应力之比趋于 $t_*^2$。 |
| [转数和拐点数相同的两支解](../../SolitonClassification/Reflection/SameCounts.lean) | 对 $d_{\min}<d<F(1)$，取 $q_j$ 为离 $j^2/|d|$ 最近的正奇数之一。对每个充分大的 $j$，有两条闭合纯膨胀子，转数同为 $(q_j-1)/2$，简单拐点数同为 $2jq_j$，最小应力比不同，分别趋于 $F(t)=d$ 的两个不同根的平方。 |

两种构造均[排除了双拐点支撑族](../../SolitonClassification/Reflection/ExcludeShort.lean)。每项存在结论可同时指定任意峰值下界和任意正的应力比容差。

## 最小周期的短证明

只需观察一个标量函数 $f$。令 $L$ 为它的一个正周期。若前半段上不存在

$$
0\le x\le y\le L/2,\qquad f(x)=f(L/2),\qquad f(y)=f(0),
$$

则 $L$ 为最小正周期。事实上，若有正周期 $b<L$，则 $b$ 和 $L-b$ 中，必有一个正周期 $y\le L/2$。把 $L/2$ 对 $y$ 取余就得到满足上式的 $x$。这一[顺序判据](../../SolitonClassification/Reflection/OrderedValues.lean)不需要估计小周期的长度。

应用时 $f$ 是按弧长读取的应力。第一段上的应力一致趋于[从 $1$ 单调降到 $a^2$ 的函数](../../SolitonClassification/Reflection/FallingWidth.lean)。有限频率下允许局部振荡。只要误差足够小，低端值就[不能先于高端值再次出现](../../SolitonClassification/Reflection/OrderedStress.lean)。由此得到[最小曲率周期](../../SolitonClassification/Reflection/CurvaturePeriods.lean)，再用转角的既约分数得到[首次闭合](../../SolitonClassification/Reflection/ShortestClosure.lean)。

## 应力和嵌入

[最小应力比](../../SolitonClassification/Reflection/MeasuredStress.lean)同时控制了构造尺度和实际极值的差。由于 $t_*^2>0$，在大应力下可应用已经验证的[转数一嵌入定理](../../SolitonClassification/Limits/SmallTurning.lean)。两支解在任何相似变换后都[至多有有限个公共点](../DistinctImages/README.zh.md)。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Reflection.FirstReturnAudit`。本组 13 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 918 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Reflection/FirstReturnAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Reflection` 中 826 个声明，其中 644 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
