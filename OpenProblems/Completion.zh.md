# 形式化范围与验收清单

[六个问题](README.md) · [已有核验记录](Verification.zh.md) · [论文目录](Topics.zh.md) · [范围基准](https://github.com/qumiha151-wq/lemniscate-stability-lean/tree/03d6466022b03389640b51e9060cc06cebbb2de6/OpenProblems)

本清单以基准版本已有的论文结论为准。各问题保留独立的 Lean 入口。后续补入的引理只服务于下表中的命题或对基准文字的遗漏核查。新推广、更好的常数、已替代的计算路线、仅供探索的例子和作者明确标为待证的问题都不进入清单。

## 收尾边界

以 [80e9020](https://github.com/qumiha151-wq/lemniscate-stability-lean/commit/80e9020d4c6bd172ec5ca3c61e489835c55794ef) 的清单状态为起点，锁定了下表三项数学任务。L4、M1、M2 均已通过 Lean 编译和分项公理检查。数学清单现已关闭。原稿基准仍为上方链接的版本。

| 编号 | 最后一项需要交付的内容 | 不要求的内容 |
| --- | --- | --- |
| L4 | 在原稿规定的小应力耗散条件下，保留空间跳跃，给出相位不增、正则切片的极限和原稿的定量结论 | 不证明附加耗散条件对所有序列自动成立 |
| M1 | 从原稿的非退化假设出发，证明共同圆盘、两种时间范围内的严格包含，并从极限返回有限频率 | 不推广到应力过零的情形 |
| M2 | 给出共同圆盘的原半径公式并接回 M1 的实际曲线 | 不优化半径，不求显式频率阈值 |

L1 至 L4、M1、M2、S1 和下列补入的原稿结论均转入复核。仅修复与基准稿的实质差异、证明依赖缺失或编译错误。中间引理必须能指向表内或已收录结论所需的一步。遗漏审计核对冻结版本中的数学断言，不把研究设想、旧路线、后续推广或文献中的独立结果变成新课题。

全库按文末四项验收。清单中须有每项对应的原稿、Lean 入口和验证范围，且无未说明的差异。GitHub 回读与最后一版清单一致即结束。未通过的条目保留未完成标记，不用中间引理的数量折算进度。

## 怎样验收一条结论

1. 标明原稿、假设、结论和对应的 Lean 声明。检查量词、归一化、时间区间、子列与几乎处处的限制。
2. 若证明分为若干步，核实前一步能提供后一步要求的假设。仅在额外假设下成立的引理不能替代原稿的最终结论。
3. 同一结论只保留一条完整证明作为验收依据。历史版本保留出处和被替代的理由，不重复形式化。
4. 验收以结论为单位，模块数和定理数只用于复核覆盖范围。

## 六个原问题

[总表](README.md#六个问题)已经列出主定理入口。本轮只复核现有结论及适用条件。稳定性、闭合自相似分类、长度增长、弧长质心逃逸、自由迁移、正长度惩罚迁移分别核查。两个迁移问题不可互相替代。长度问题的对数增长反例与有限尺度下的条件性上界分开记录。

## 需要逐项对照的现有研究稿

| 编号 | 原稿及验收目标 | 核对状态 |
| --- | --- | --- |
| L1 | [正应力下的相位](LengthGrowth/Research/LongChords/MacroscopicPhase.md) 的子列、实际曲线到极限方程、相位不增和正则切片公式 | [主定理及正则切片公式](LengthGrowth/Research/MacroscopicPhase/README.zh.md)已经编译。初端按原稿的闭时间段光滑解释。 |
| L2 | [相位坐标](LengthGrowth/Research/LongChords/PhaseCoordinates.md) 的局部等号、停钟区间、物理时间演化、能量恒等式及原稿中的估计 | 已完成。已核实[物理时间演化](LengthGrowth/Research/PhaseRealization/README.zh.md)、[能量和长度恒等式、损失测度、四次根界及投影系数](LengthGrowth/Research/OptimalVelocity/README.zh.md)。[小集合上无力集中](LengthGrowth/Research/MarkedConcentration/README.zh.md)已编译。[带标记测度](LengthGrowth/Research/MarkedLimit/README.zh.md)和[平方误差极限](LengthGrowth/Research/MarkedSquare/README.zh.md)已核实，保留内部时间限制。 |
| L3 | [长度恢复](LengthGrowth/Research/LongChords/LengthRecovery.md) 的内部紧时间区间一致收敛、应力恢复及长度导数 | 已完成。[长度恢复](LengthGrowth/Research/MaterialRecovery/README.zh.md)和[应力及长度导数](LengthGrowth/Research/ActualRecovery/README.zh.md)使用 L1、L2 的同一条子列。 |
| L4 | [允许应力为零的相位不等式](LengthGrowth/Research/LongChords/PhaseThroughZeros.md) 的原有假设、空间跳跃、相位极限及定量式 | 已完成。[总定理](LengthGrowth/Research/ZeroConclusion/README.zh.md)与[分步核验](LengthGrowth/Research/PhaseThroughZeros/README.zh.md)允许应力为零并保留空间跳跃。用式（2）或极限的式（9）。仅截断相位在正物理时长上严格下降。 |
| M1 | [共同圆盘](Migration/Research/PhaseHulls/StrictPhaseHulls.md) 的初末迹、严格包含与有限频率结论 | 已完成。[共同圆盘](Migration/PhaseHulls/Research/CommonDisk/README.zh.md)与[两种严格包含](Migration/PhaseHulls/Research/StrictHulls/README.zh.md)均回到实际曲线，包含时间端点。 |
| M2 | [共同圆盘的明确半径](Migration/Research/PhaseHulls/ExplicitPhaseRadius.md) | 已完成。[显式常数](Migration/PhaseHulls/Research/RadiusConstants/README.zh.md)接入 [Radius.common_disk](Migration/PhaseHulls/PhaseHullFlow/CommonDisk.lean)。频率阈值仍由紧性给出。 |
| S1 | [旋转参数的聚点](SolitonClassification/Pitch/PitchAccumulation.txt) | 已完成。从完整网格核实[指定区间、可数稠密性和双侧聚点](SolitonClassification/Research/PitchDensity/README.zh.md)，以及[分支上任意闭合周期的能量代价与有限性](SolitonClassification/Research/BranchCost/README.zh.md)。 |

[专题目录](Topics.zh.md)中的基准稿按上面的收尾边界统一审计。以下两条是已核实的原稿遗漏。

- [无理转角的像闭包](SolitonClassification/Research/BranchAnnulus/README.zh.md)已核实。出处为 [CandidatePitchBranchScope](SolitonClassification/Pitch/CandidatePitchBranchScope.txt) 末段。
- [固定能量上界下的完整参数谱](SolitonClassification/Research/PitchSpectrum/README.zh.md)已核实有限区间结构、解析族和全部能量水平的择一结论。出处为 [EnergyCappedPitchSpectrum](SolitonClassification/Pitch/EnergyCappedPitchSpectrum.txt)。 [统一间隙、最小值和非圆极限子列](SolitonClassification/Research/PitchAttainment/README.zh.md)已编译。 [同一极限处的解析弧](SolitonClassification/Research/ZeroPitchArc/README.zh.md)已完成。

## 全库验收

- [ ] 审核各条论断与 Lean 入口，记录已被替代的版本，列出结论强度或假设上的差别。
- [ ] 以最终版本的源码和依赖为准，检查全部保留工程、独立审计入口和证书回放。说明哪些依赖按哈希复用。
- [ ] 检查声明依赖的公理，限于 `propext`、`Classical.choice`、`Quot.sound`。核查占位证明、额外公理及仅在历史辅助程序中出现的原生计算。
- [ ] 同步总览、论文和最终成果清单，核对 GitHub 分支的文件与提交。上面各项通过后收尾。
