# 经过非圆极限点的解析弧

[原稿第 2 节](../../Pitch/EnergyCappedPitchSpectrum.txt) · [极限子列](../PitchAttainment/README.zh.md) · [端点换参数](../RootLifting/README.zh.md) · [最终定理](../../SolitonClassification/PitchSet/ZeroPitchArc.lean)

`ClosedSimilarity.Preparation.PitchSet.zero_arc` 从固定能量上界内一列非零旋转参数趋于零出发，同时给出以下对象。

- 标准化射击数据及其一条收敛子列。
- 该子列的极限所表示的实际闭合解。它非圆、无旋转，仍满足给定能量上界。
- 一条解析弧 $g$，其中 $g(0)$ 恰好是该极限的射击数据。在 $0<t<\delta$ 时，$g(t)$ 给出非圆、旋转参数非零的实际闭合解，且能量上界不变。弧在端点 0 的邻域也解析。结论不要求弧包含子列上的每个点，也没有假设旋转参数在端点的一阶导数非零。

## 如何接上端点

[竖直分层](../../SolitonClassification/PitchSet/IncidentStrips.lean)在基底解析弧上把有序实根作幂次换参数。两条根之间的开带可以用同一个参数选取一条解析弧。选取的弧在端点也回到指定中心。

[局部选择](../../SolitonClassification/PitchSet/IncidentCells.lean)沿用仓库的实解析预备定理和有限零集检验。把初始纤维缩到只有中心可能是根的范围，按维数归纳，得到该邻域内每个区块通向中心的解析弧。闭包条件保证有一个区块满足所需的全部检验。

最后对回归方程、非圆条件、能量上界和旋转参数非零共同应用选择结论，再由射击重建实际闭合解。

## 复核

在 [SolitonClassification](../../lakefile.lean) 运行 `lake build SolitonClassification.PitchSet.ZeroPitchArcAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 405 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/PitchSet/ZeroPitchArcAudit.lean)覆盖本次导入的 `ClosedSimilarity.Preparation.PitchSet` 中 91 个声明，其中 75 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
