# 最终成果与验收清单

[四页中文总览](Results.zh.pdf) · [六个问题](README.md) · [专题与论文稿](Topics.zh.md) · [分项核验](Verification.zh.md) · [全库报告](Audit/README.zh.md)

本次验收以[冻结版本](https://github.com/qumiha151-wq/lemniscate-stability-lean/tree/03d6466022b03389640b51e9060cc06cebbb2de6/OpenProblems)中的现行研究成果为准。[收尾约定](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/2deed3a4d66f7917eb5f244b6937a34e07b25173/OpenProblems/Completion.zh.md)把最后的数学任务锁定在 L4、M1、M2。三项已经完成。以下按结论列出原稿、Lean 声明和适用条件。不同问题保留各自的工程与证明入口。

## 六个原问题

| 问题与原稿 | 已核验的结论 | 直接查看 Lean 陈述 |
| --- | --- | --- |
| [双扭线稳定性](../Lemniscate.lean)与[谱隙](LemniscateSpectrum/README.zh.md) | 对每个正覆盖次数，曲率偏差充分小时有全时光滑解。按尺度归一并重参数化后，各阶空间导数收敛至旋转后的参考曲线。谱隙满足 $M^2g_M\to\pi^2D>0$。 | [假设](../Lemniscate/LemniscateStabilityStatement.lean#L108) · [lemniscate_stability](../Lemniscate/LemniscateStability.lean#L334) · [spectral_stability](LemniscateSpectrum/LemniscateSpectrum/Theorem.lean#L53) |
| [闭合自相似分类](SolitonClassification/Research/Moduli/README.zh.md) | 有向遍历、原始曲线和图像各有唯一参数表示。有界能量内只有有限个解析参数块，指定 $U=L\int k^2\,ds$ 后每块至多三个自由参数。 | [all_shapes](SolitonClassification/SolitonClassification/ArcAnswer.lean#L54) · [all_images](SolitonClassification/SolitonClassification/ArcConclusion.lean#L39) · [全局分类](SolitonClassification/SolitonClassification/Moduli/Theorem.lean#L25) · [等能分类](SolitonClassification/SolitonClassification/Moduli/Theorem.lean#L42) |
| [长度增长](LengthGrowth/Research/AllTurnLimits/README.zh.md) | 存在同一个 $c>0$，对每个整数转数都有一条全时纯法向光滑解，始终恰有六个简单拐点，且 $L(t)\sim c\,t^{1/4}\log t$。 | [all_turn_limits](LengthGrowth/LengthGrowth/TwoEnds/AllTurnLimits.lean#L27) |
| [弧长质心逃逸](CentroidEscape/Research/Radial/README.zh.md) | 无穷多条两两不相似的转数一初始曲线，其质心为 $(b_n(1+4t)^{1/4},0)$，$b_n>0$，且 $b_n\to\infty$。 | [radial_centroid](CentroidEscape/Research/Radial/RadialCentroid/CentroidTheorem.lean#L43) |
| [自由流迁移](Migration/Research/EmbeddedMigration/README.zh.md) | 给定正初始长度和任意间隔，可从嵌入初值整体越过直线。指定任意非零转数的版本允许多重覆盖。 | [embedded_gap](Migration/Migration/Carrier/WeightedOval/EmbeddedMigration.lean#L333) · [prescribed](Migration/Migration/Carrier/WeightedOval/FreeMigration.lean#L34) |
| [正长度惩罚流迁移](PenalizedMigration/Research/EmbeddedPenalty/README.zh.md) | 任意有界非负系数区间共用初始简单曲线和观察时间，间隔与初始长度之比可任意大。若指定长度，充分小即可。 | [crossing](PenalizedMigration/PenalizedMigration/Carrier/EmbeddedPenalty.lean#L18) · [oriented_family](PenalizedMigration/PenalizedMigration/Carrier/EmbeddedPenalty.lean#L69) · [short_lengths](PenalizedMigration/PenalizedMigration/Carrier/EmbeddedPenalty.lean#L42) |

每个存在性命题可选自己的初始曲线。自由流与正惩罚流各自还有零转数的例子，见[自由流](Migration/KernelReplay/README.zh.md)和[惩罚流](PenalizedMigration/KernelReplay/README.zh.md)的独立入口。

## 原稿逐项验收

L1 至 L3 使用同一条子列。取 $K_j\to\infty$，假设共同时间段上 $L_j/K_j$ 和归一化应力模 $S_j$ 都在两个正常数之间。M1、M2 对满足相应上下界且频率充分大的曲线成立，均保留应力正下界。

| 编号与原稿 | 保留的条件与结论 | 证明入口 |
| --- | --- | --- |
| L1　[正应力相位](LengthGrowth/Research/LongChords/MacroscopicPhase.md) | 从实际序列得到极限、局部损失和位置方程。相位不增，内部物理时间的相位恒定。沿时钟收敛且损失有界的切片列恢复相位。 | [macroscopic_phase](LengthGrowth/LengthGrowth/LongChords/MacroscopicPhase.lean#L163) · [bounded_slices](LengthGrowth/LengthGrowth/LongChords/MacroscopicPhase.lean#L152) · [说明](LengthGrowth/Research/MacroscopicPhase/README.zh.md) |
| L2　[相位坐标](LengthGrowth/Research/LongChords/PhaseCoordinates.md) | 转回物理时间，核验能量与长度恒等式、内部损失测度、四次根估计、投影系数和带标记的平方误差。内部时间结论不排除端点损失。 | [物理时钟](LengthGrowth/LengthGrowth/LongChords/InteriorEnergy.lean#L80) · [能量恒等式](LengthGrowth/LengthGrowth/LongChords/InteriorConvergence.lean#L107) · [局部等号](LengthGrowth/LengthGrowth/LongChords/OptimalVelocity.lean#L197) · [marked_square](LengthGrowth/LengthGrowth/LongChords/MarkedSquare.lean#L281) · [说明](LengthGrowth/Research/OptimalVelocity/README.zh.md) |
| L3　[长度恢复](LengthGrowth/Research/LongChords/LengthRecovery.md) | 在内部紧时间区间，长度一致收敛，应力向量在空间 $L^2$ 中关于时间一致收敛。极限长度绝对连续、严格递增，导数公式几乎处处成立。 | [actual_recovery](LengthGrowth/LengthGrowth/LongChords/ActualRecovery.lean#L166) · [说明](LengthGrowth/Research/ActualRecovery/README.zh.md) |
| L4　[允许零应力](LengthGrowth/Research/LongChords/PhaseThroughZeros.md) | 假设原稿式（1）和正则化损失界（2），允许零应力和空间跳跃。原相位在整个时钟区间不增，损失一致有界的移动切片上相位收敛。式（19）只对正截断参数和正物理时长给出严格下降。给定极限时可改用式（9）。 | [phase_through_zeros](LengthGrowth/LengthGrowth/LongChords/ZeroConclusion.lean#L60) · [给定极限](LengthGrowth/LengthGrowth/LongChords/ZeroConclusion.lean#L50) · [说明](LengthGrowth/Research/ZeroConclusion/README.zh.md) |
| M1　[共同圆盘与严格包含](Migration/Research/PhaseHulls/StrictPhaseHulls.md) | 整个闭区间共用同一圆盘。严格包含要求时间差至少为 $\delta>0$，此外还要求较早时刻至少为 $\delta$，或满足两种初始力条件之一。 | [strict_hulls](Migration/PhaseHulls/PhaseHullFlow/StrictHulls.lean#L230) · [初末迹及有限频率](Migration/PhaseHulls/Research/StrictHulls/README.zh.md) |
| M2　[显式半径](Migration/Research/PhaseHulls/ExplicitPhaseRadius.md) | 圆盘半径为原稿给出的 $\rho K$，无需初始力条件，频率阈值由紧性给出。 | [common_disk](Migration/PhaseHulls/PhaseHullFlow/CommonDisk.lean#L272) · [半径常数](Migration/PhaseHulls/Research/RadiusConstants/README.zh.md) |
| S1　[旋转参数聚点](SolitonClassification/Pitch/PitchAccumulation.txt) | 在 $b_0\pm5\cdot10^{-34}$ 确定的开区间有可数稠密的实现集。认证根为双侧聚点。该分支上任意闭合周期满足能量代价，固定能量上界只留有限个闭合参数。 | [specified_interval](SolitonClassification/PitchLinuxFollowup/Branch/ConcreteDensity.lean#L21) · [certified_cost](SolitonClassification/PitchLinuxFollowup/Branch/ConcreteCost.lean#L14) · [网格说明](SolitonClassification/Research/PitchDensity/README.zh.md) |

**初端光滑性。** 以上相位及凸包定理用 `SmoothStart` 表示初端存在局部光滑延拓。初端通量用到五阶导数。基础类型 `ForwardImmersion` 单独只要求到四阶连续。负时间延拓无需满足流方程。

### 核查中补入的两项

- [旋转分支说明末段](SolitonClassification/Pitch/CandidatePitchBranchScope.txt)的无理转角结论由 [certified_annulus](SolitonClassification/PitchLinuxFollowup/Branch/ConcreteAnnulus.lean#L14) 核验。延拓轨道的像闭包是闭圆环。
- [旋转参数谱原稿](SolitonClassification/Pitch/EnergyCappedPitchSpectrum.txt)取 $EL=U/2$ 的上界。非圆解允许零旋转时，参数谱是[有限个闭区间的并](SolitonClassification/SolitonClassification/PitchSet/PitchCompact.lean#L96)，允许退化为点。只取旋转解时删去零。另见[所有能量的择一结论](SolitonClassification/SolitonClassification/PitchSet/PitchSpectrum.lean#L125)、[统一间隙](SolitonClassification/SolitonClassification/PitchSet/PitchGap.lean#L105)、[最小值与极限子列](SolitonClassification/SolitonClassification/PitchSet/PitchLimit.lean#L27)和[经过同一极限点的解析弧](SolitonClassification/SolitonClassification/PitchSet/ZeroPitchArc.lean#L21)。

## 全库验收与停止标准

- [x] **成果覆盖。** 六个原问题、L1 至 L4、M1、M2、S1 和两项原稿遗漏均有对应的 Lean 入口。其余专题见[分步证明与相关专题](Verification.zh.md#分步证明与相关专题)。[逐文件核查](Audit/Scope.zh.md)保留旧路线、说明性示例与未决研究设想的区别。
- [x] **编译与依赖。** 14 个现行工程的 11,915 个库模块完成增量编译和哈希核对。19,349 条库内导入关系无差异，独立核验入口与具体证书另列。详见[编译与回放](Audit/README.zh.md)。
- [x] **公理。** 全部库模块去重后有 435,807 个声明，其中 290,754 个定理。项目自设公理及超出允许名单的依赖均为零。[汇总数据](Audit/summary.json)和[复核脚本](Audit/verify.py)可用于逐项核对。
- [x] **交付。** [论文目录](Topics.zh.md)、[四页 PDF](Results.zh.pdf)、[LaTeX 源码](Results.zh.tex)、[核验目录](Verification.zh.md)与本清单在同一研究分支。各问题仍分开组织。

验收以这些现行结论、全库检查和分支文件一致为终点。高能形状逐一枚举、自动镜面对称性、零应力耗散条件能否自动成立等问题仍未解决。它们以及旧计算路线的重新实现不在本次范围内。
