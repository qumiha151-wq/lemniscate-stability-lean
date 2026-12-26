# 近最短闭解分类定理

[证明索引](../NearMinimum/README.zh.md) · [代表曲线](../../SolitonClassification/NearMinimum/UnsignedRepresentative.lean) · [分类总定理](../../SolitonClassification/NearMinimum/NearMinimumClassification.lean)

入口为 `ClosedSimilarity.Limits.NearMinimum.Radial.near_minimum_classification`。令 $A$ 为最大应力的平方根，$L$ 为所给周期的长度，归一化取 $a^2+b^2=1$。定理选出一个共同截面高度、整数下界 $N$、正数 $\eta$ 和振幅下界 $R$。

- `catalog` 对每个 $n\ge N$ 给出代表。第一截面符号固定为正。末截面在奇数时为正，偶数时为负。由 [Geometry](../../SolitonClassification/NearMinimum/IndexedProfiles.lean) 读出旋转或纯膨胀、最小正周期、转角和对称性。
- `vanishing` 和 `sharp` 给出整个代表序列的 $A\to\infty$、$L-\Lambda_*A\to0$ 及最优对数余项系数。
- `sequence` 对任意满足上述前两个极限的归一化序列给出最终分类。`window` 直接处理 $A\ge R$ 且 $L-\Lambda_*A\le\eta$ 的单个周期。
- `Listed` 同时给出带符号的参数曲线全等、中心标记的内在性，以及存在唯一 $n\ge N$ 使图像与代表曲线相似。允许平移、缩放和反射。唯一性使用[反向与镜像不变性](../IntrinsicLabel/README.zh.md)。

$N$ 控制标号的起点，$R$ 控制穷尽性适用的范围。代表本身由极限性质保证最终进入固定窗口。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.NearMinimumClassificationAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1676 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/NearMinimumClassificationAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 3448 个声明，其中 2408 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
