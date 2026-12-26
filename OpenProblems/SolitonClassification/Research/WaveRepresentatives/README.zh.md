# 同一对首次截面上的奇偶两族

[分类索引](../NearMinimum/README.zh.md) · [径向零点](../../SolitonClassification/NearMinimum/CentralInflection.lean) · [旋转分支的截面](../../SolitonClassification/NearMinimum/RotatingLabels.lean) · [`Code` 与 `Families`](../../SolitonClassification/NearMinimum/WaveRepresentatives.lean)

在一个固定的正截面高度上同时取两族代表。`ReadingAt` 用弧长记录中心标记、两侧首次达到给定高度的距离、两个带符号的坐标读数和开区间中的曲率零点数。`Code.unique` 保证这些数据确定唯一的符号对和计数。

| 族 | 两侧符号 | 充分大时的振荡段计数 | 证明 |
| --- | --- | --- | --- |
| 旋转膨胀 | 同号，由旋转参数的符号确定 | $2(n+N_r)+1$ | `Rotations.code` |
| 纯膨胀 | 正、负，按正总转角定向 | $2(n+N_p)$ | `Reflections.code` |

$N_r,N_p$ 是两个固定的起始偏移量。旋转族的整周期零点数比表中多一个。射击原点是单零点，向两侧离开时直到构造截面均无其他零点。单位生成元变换后，截面坐标仍有统一正下界，所以论文选定的两侧首次截面都足够早。这也解释了为何不能将旋转族原先的整周期偶数计数直接当作分类标签。

此处给出两族的存在及其标签。唯一性使用[已验证的同符号、同计数比较](../SignedUniqueness/README.zh.md)。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.WaveRepresentativesAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1669 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/WaveRepresentativesAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 3305 个声明，其中 2300 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
