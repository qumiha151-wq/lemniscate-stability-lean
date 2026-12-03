# Miura–Wheeler 论文中的公开问题

每个问题的证明和核验记录都可以从表格右栏打开。[原论文第 1.2 节](https://arxiv.org/html/2404.12619v3#S1.SS2)

| 公开问题 | 当前结果 | 证明与核验 |
| --- | --- | --- |
| 伯努利双扭线的稳定性 | 已有证明保存在仓库根目录。 | [原有 Lean 项目](../Lemniscate.lean) |
| 弧长质心能否逃向无穷远？ | 能。存在一条光滑闭自由弹性流，其弧长质心的横坐标趋于正无穷。具体例子的存在性已获完整 Lean 核验。 | [质心逃逸的验证记录](CentroidEscape/FullVerification.txt) |
| 闭曲线能否在自由弹性流下整体迁移到直线另一侧？ | 能。计算机辅助证明给出一个例子，初始整条曲线与后来整条曲线在竖直方向至少相隔 0.01083672。Lean 已核验 454 个时间段的误差累计。另一套谱估计也覆盖全部 454 段，所需的 543 个整数结果已用两种乘法独立核对。完整演化仍使用书面分析与外部证书。 | [迁移证明](Migration/Research/UnforcedFlow/CertifiedMigration.md) · [真实曲线的误差累计](Migration/Research/UnforcedFlow/ClockJacobiTransport.md) · [独立谱估计与复算数据](Migration/Research/UnforcedFlow/RiccatiForm/CoefficientProof.md) |
| 带正长度惩罚的闭曲线能否整体迁移？ | 能。对每个给定的正惩罚系数，已经写出一个具体的光滑闭曲线初值。两套有理数复算均验证了整条曲线的严格分隔。真实曲线的缩放已通过 Lean，逐段演化的证明仍使用分析推导与外部证书。 | [显式初值和逐段验证](PenalizedMigration/Research/ExplicitPenalty/README.md) · [独立 Lean 项目](PenalizedMigration/README.md) |
| 哪些闭曲线会自相似地演化？ | **全局分类仍未解决。** 已验证无穷多个闭合膨胀解，也在伯努利双扭线及另外五个解附近得到局部分类。Lean 已验证两个指定参数区间各含一个闭合膨胀解，转数分别为 +1 和 −1。 | [无穷族](SolitonClassification/SolitonClassification/ZeroAngleClosedFamilies.lean) · [局部分类](SolitonClassification/Research/BernoulliReturnClassification/TrappedProfiles.md) · [两个闭合解的核验](SolitonClassification/Research/FourAxisReplay/FourAxisReplay.md) · [曲率阈值](SolitonClassification/Research/CurvatureExcursion/WholeOrbitExcursion.md) |
| 每条光滑闭自由弹性流的长度都满足 $L(t)=O(t^{1/4})$ 吗？ | **一般情形仍未解决。** 在初始长度与曲率满足明确条件时，Lean 已验证这一上界。尚无对所有初值成立的证明，也没有找到一条违反上界的流。 | [长度增长项目](LengthGrowth/STATUS.txt) · [两个能量能同时增长的例子](LengthGrowth/Research/TangentSpectrum/SimultaneousGrowth/SimultaneousTangentProductGrowth.md) |

另外，仓库验证了非闭曲线中存在非直线的完整平移解。[开放曲线平移解](OpenTranslators/)

## 已有文献

Kemmochi 与 Miura、以及 Miura 的后续论文，分别处理带边界的开放曲线的迁移。上述两个闭曲线项目给出了不同初始曲线与演化条件下的证明。[2024 年论文](https://doi.org/10.1016/j.matpur.2024.02.003) · [2025 年论文](https://doi.org/10.1093/imrn/rnaf148)

Andrews 与 Wheeler 的预印本证明了无穷多个几何上不同的自相似膨胀解。Novaga 的预印本证明了当初始曲线满足 $L\int k^2\,ds\le 4\pi^2+8/3$ 时，整条曲线无法越过直线。[膨胀解](https://arxiv.org/abs/2601.21227) · [小能量条件下的非迁移](https://arxiv.org/abs/2611.07242)

[项目历次核验记录](STATUS.txt)
