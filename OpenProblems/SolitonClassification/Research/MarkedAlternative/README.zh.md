# 同一波段计数下的两种可能

[分类索引](../NearMinimum/README.zh.md) · [径向差分判据](../RadialResponse/README.zh.md) · [研究稿](../HighStress/NearMinimumClassification.md)

从单位生成元归一化的实际闭合曲线出发，假设最大应力趋于无穷，绝对长度余项趋于零。`select_sheets` 给出同时适用于所有充分小截面高度的子列、中心标记和两端符号。固定截面后，用振荡弧上的拐点数作为整数标号。

[`Sheet.alternative`](../../SolitonClassification/NearMinimum/MarkedAlternative.lean) 比较具有相同标号、相同有序符号和相同截面高度的两列曲线，得到以下两种可能。

* 从某项起，生成元和中心四个标量初值都相同。平移弧长原点后，一个平面旋转同时对应所有位置和切向量。
* 可以提取子列，构造正的归一化距离 $d$，使两个半径比、公共旋转参数和两个转角的差商都有极限 $U,V,K,L_+,L_-$，且 $(U,V,K,L_+-L_-)\ne0$。

## 从实际数据到归一化

[RadialDistance](../../SolitonClassification/NearMinimum/RadialDistance.lean) 在每一侧取半径比、旋转参数和径向三分量加权差异的最小共同上界，再取两侧较大者。闭区间紧性保证最小上界能达到。若它为零，生成元和中心数据必相同。

[NormalizedSheets](../../SolitonClassification/NearMinimum/NormalizedSheets.lean) 验证差商有界、序列提取以及归一化条件。截面位置、符号和旋转参数的极限均来自实际闭合解的必要条件。

[MarkedAlternative](../../SolitonClassification/NearMinimum/MarkedAlternative.lean) 用标量系统唯一性和支撑向量公式恢复两条曲线的全局旋转关系。剩下的唯一性问题是用振荡弧匹配排除第二种可能。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.MarkedAlternativeAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1627 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/MarkedAlternativeAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 1585 个声明，其中 1105 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
