# 文稿遗漏核查

[最终清单](../Completion.zh.md) · [逐文件对照表](review.tsv) · [专题目录](../Topics.zh.md) · [冻结版本](https://github.com/qumiha151-wq/lemniscate-stability-lean/tree/03d6466022b03389640b51e9060cc06cebbb2de6/OpenProblems)

核查要回答两个问题。冻结稿中作为研究成果交付的结论是否有对应的 Lean 证明？现行表述有没有省去证明所需的条件？范围按[收尾清单](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/2deed3a4d66f7917eb5f244b6937a34e07b25173/OpenProblems/Completion.zh.md)确定。后续只补证明所需的步骤、原稿遗漏和复核发现的问题。

## 怎么查

1. 从冻结提交 `03d6466` 的 `OpenProblems` 取回文稿。按 Git 文件对象核对 1,312 份 Markdown、641 份纯文本和 67 份 TeX，共 2,020 份。旧的数值生产档案另存，不进入这组文稿。双扭线稳定性在[仓库根工程](../../Lemniscate.lean)单独对照。
2. 沿六个问题和专题目录核查主命题。对照原稿与声明中的量词、归一化、时间范围、取子列的顺序、端点和正则性。对分步证明，检查最后一步使用的输入是否能从先前步骤取得。
3. 另用中英文关键词查找容易遗漏的范围说明，分别筛出 158 和 41 份互不重复的文件。逐项记录指向的现行依据以及限制。表中两个路径均相对于 `OpenProblems`，第一列属于冻结版本，第三列属于当前版本。
4. 旧核验记录仅说明当时检查过的文件。代码改名、入口增加导入或证明已替换时，以现行文件及依赖为准。关键词筛查不能判断数学命题是否等价，Lean 也不会自动核对自然语言原稿。

## 199 份文件如何归类

每份文件计一次。一份文件可以含有多条命题，具体判断见[最后一列](review.tsv)。这些数目统计文件，不用于计算完成百分比。

| 类别 | 份数 | 处理 |
| --- | ---: | --- |
| 现行结论 | 38 | 追至当前定理或直接说明该定理的核验页 |
| 旧路线 | 63 | 标出接替它的证明，保留原文件供追溯 |
| 范围说明 | 52 | 列出相应的条件或结论边界，不能据此宣称整篇旧稿已形式化 |
| 补充讨论 | 33 | 区分已证明的命题与模型、示例、额外锐性及早期推演 |
| 版本说明 | 10 | 按现行目录与定理更新理解 |
| 研究设想 | 3 | 保留待证状态 |

## 影响结论的限制

- **相位与长度。** [L1](../LengthGrowth/Research/MacroscopicPhase/README.zh.md) 及有关实际流定理用 `SmoothStart` 表达闭时间段光滑。初端有局部光滑延拓，延拓在负时间无需满足流方程。初端通量用到五阶导数，仅有基础类型 `ForwardImmersion` 的初端四阶连续性不足以应用该步。[L2](../LengthGrowth/Research/OptimalVelocity/README.zh.md) 的耗散测度与 [L3](../LengthGrowth/Research/ActualRecovery/README.zh.md) 的一致恢复限于内部时间。不能从中排除端点的损失。
- **零应力。** [L4](../LengthGrowth/Research/ZeroConclusion/README.zh.md) 允许空间跳跃。实际流序列的定理使用原稿式（2），给定极限的版本可用式（9）。原相位在整个时钟区间不增。严格下降结论要求正截断参数和正物理时长。
- **共同圆盘与严格包含。** 正应力下的[共同圆盘](../Migration/PhaseHulls/Research/CommonDisk/README.zh.md)不要求初始力小。对时间差至少为正数 $\delta$ 的[严格包含](../Migration/PhaseHulls/Research/StrictHulls/README.zh.md)，若较早时刻小于 $\delta$，则用初始力的两种充分条件之一。圆盘半径有公式，频率阈值由紧性给出。
- **旋转参数。** [指定区间](../SolitonClassification/Research/PitchDensity/README.zh.md)中有可数稠密的实现集。[分支能量代价](../SolitonClassification/Research/BranchCost/README.zh.md)与[无理转角的像闭包](../SolitonClassification/Research/BranchAnnulus/README.zh.md)针对该分支。[完整参数谱](../SolitonClassification/Research/PitchSpectrum/README.zh.md)的固定能量上界使用 $EL$，其中 $E=\frac12\int k^2\,ds$。对所有能量取并的择一结论没有判定哪种情形发生。
- **分类。** [有限维分类](../SolitonClassification/Research/Moduli/README.zh.md)覆盖所有能量，未逐一枚举高能形状。[三类形状定理](../SolitonClassification/Research/ThreeShapes/README.zh.md)保留镜面对称假设。自动镜面对称性仍是研究设想。
- **迁移。** [自由流](../Migration/Research/EmbeddedMigration/README.zh.md)可指定任意正初始长度。[正惩罚流](../PenalizedMigration/Research/EmbeddedPenalty/README.zh.md)使用有界系数区间，指定正初始长度时要求充分小。零转数的回放与初始曲线无自交的解析证明各有自己的结论。

## 何时结束

以[验收清单](../Completion.zh.md)所列现行结论、完整工程复核、公理检查和论文同步为准。历史生产程序、用于寻找例子的数值试算、对已替代证明的重新实现以及未提出为定理的进一步猜想均不延长本次验收。
