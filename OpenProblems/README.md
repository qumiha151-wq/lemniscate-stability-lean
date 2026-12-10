# Miura–Wheeler 论文中的公开问题

每个问题的证明和核验记录都可以从表格右栏打开。[原论文第 1.2 节](https://arxiv.org/html/2404.12619v3#S1.SS2)

| 公开问题 | 当前结果 | 证明与核验 |
| --- | --- | --- |
| 伯努利双扭线的稳定性 | 已有证明保存在仓库根目录。 | [原有 Lean 项目](../Lemniscate.lean) |
| 弧长质心能否逃向无穷远？ | 能。存在一条光滑闭自由弹性流，其弧长质心的横坐标趋于正无穷。具体例子的存在性已获完整 Lean 核验。 | [质心逃逸的验证记录](CentroidEscape/FullVerification.txt) |
| 闭曲线能否在自由弹性流下整体迁移到直线另一侧？ | 能。计算机辅助证明给出一个闭曲线例子。独立复算覆盖全部 454 个时间段和 3312 个频带：初始时整条曲线低于直线 $y=0.225$，后来整条曲线高于它，竖直间隔至少为 0.01065625。Lean 已核验逐段误差累计和谱估计中的舍入误差传播。完整演化仍使用书面分析与外部计算。第 176 至 226 段的九个输入场均已从原始系数获得 Lean 核验，在最后一段，Lean 已从原始系数验证全部三个矩阵误差项，并证明对任意周期扰动都成立的积分估计。 | [迁移证明](Migration/Research/UnforcedFlow/CertifiedMigration.md) · [独立复算与两端位置](Migration/Research/UnforcedFlow/IndependentInteger/README.md) · [舍入误差的 Lean 证明](Migration/Research/UnforcedFlow/RiccatiForm/RoundingProof.md) · [真实曲线的误差累计](Migration/Research/UnforcedFlow/ClockJacobiTransport.md) · [各时间段的接续证明](Migration/Research/UnforcedFlow/RestartComparison.md) · [连续 27 段的输入核验](Migration/Research/UnforcedFlow/RiccatiForm/Source200to223.md) · [最后一段的完整谱估计](Migration/Research/UnforcedFlow/RiccatiForm/RawMatrix226.md) · [新增 24 段的原始系数核验](Migration/Research/UnforcedFlow/RiccatiForm/Source176to199.md) · [51 段的周期积分与剩余条件](Migration/Research/UnforcedFlow/RiccatiForm/ZeroSpectrum.md) |
| 带正长度惩罚的闭曲线能否整体迁移？ | 能。对每个正惩罚系数，计算机辅助证明都给出了具体初值。真实曲线的缩放，以及长度惩罚对法向变分能量的贡献，已通过 Lean。逐段演化仍使用分析推导与外部计算。 | [初值与验证](PenalizedMigration/Research/ExplicitPenalty/README.md) · [惩罚项的能量估计](PenalizedMigration/Research/ExplicitPenalty/JacobiPenalty.md) |
| 哪些闭曲线会自相似地演化？ | **全局分类仍未解决。** 现在有一条低能量分类定理。设尺度不变的弯曲能量为 $U=L\int k^2\,ds$。在 $U$ 不超过闭曲线发生自交所需的最低能量（约 112.44）时，闭合自相似解只能是绕行一次的圆。文稿包含等号情形，Lean 已验证关键数值不等式。 已验证无穷多个闭合膨胀解，并在伯努利双扭线和另外五个解附近得到局部分类。四个指定参数区间中，转数分别为 +1、−1、+2、−2 的闭合解已通过 Lean。对正膨胀率、曲率非常数的相似解，任一点的曲率及其前八阶弧长导数可确定带标记点的轨道，精确到定向刚体运动。对任意给定的光滑闭合平面浸入，Lean 已证明一个六阶曲率行列式处处为零，当且仅当该曲线是正膨胀率的自相似解。这个判据也涵盖重复绕行的圆。另有一个 50 重旋转对称的例子，其最短闭合周期内切线顺时针转 51 圈。存在性证明结合区间算术与微分方程估计，Lean 核验了其中的代数结论。 | [无穷族](SolitonClassification/SolitonClassification/ZeroAngleClosedFamilies.lean) · [局部分类](SolitonClassification/Research/BernoulliReturnClassification/TrappedProfiles.md) · [闭合解核验](SolitonClassification/Research/FourAxisReplay/FourAxisReplay.md) · [八阶识别定理](SolitonClassification/Research/LocalParameterRigidity/SharpEightJet.md) · [六阶曲率判据](SolitonClassification/Research/LocalParameterRigidity/SixthOrderRecognition.md) · [闭曲线的单行列式判据](SolitonClassification/Research/LocalParameterRigidity/ClosedCurveDeterminant.md) · [反曲点处的四个初值](SolitonClassification/Research/InflectionSection/InflectionModuli.md) · [50 重旋转对称的例子](SolitonClassification/RotatingCertificate/RationalRotationFifty/FiftyBlockRotation.md) · [绕中心一圈与切线转 51 圈](SolitonClassification/RotatingCertificate/FiftyRotationAnnulus/AnnulusAndCentreWinding.md) · [低能量分类及其形式化范围](SolitonClassification/Research/LowBending/OneTurnThreshold.md) |
| 每条光滑闭自由弹性流的长度都满足 $L(t)=O(t^{1/4})$ 吗？ | **一般情形仍未解决。** 已证明两类初值满足四次根上界：一类是初始长度与弯曲能量的乘积足够小，另一类是曲率具有足够多重复单元且每个单元的弯曲能量满足文稿中的界。第二类允许整条曲线的归一化弯曲能量任意大。Lean 已验证对称曲率的长度估计，文稿用流的唯一性证明对称性从初始时刻一直保持。另有曲率频谱条件可推出长度上界；对满足文中曲率梯度衰减条件的实际几何流，相应的长度与能量估计已经通过 Lean。 | [长度增长项目](LengthGrowth/STATUS.txt) · [切向频谱的时间估计](LengthGrowth/Research/TangentSpectrum/TimeAction/SignedBandAction.md) · [两个能量同时增长的例子](LengthGrowth/Research/TangentSpectrum/SimultaneousGrowth/SimultaneousTangentProductGrowth.md) · [由法向速度判定长度上界](LengthGrowth/Research/TangentSpectrum/TimeAction/SimilarityRate.md) · [旋转对称初值与圆收敛](LengthGrowth/Research/RotationalCells/RotationalBasin.md) · [曲率频谱与长度增长](LengthGrowth/Research/CriticalCurvatureSpectrum/CriticalCurvatureSpectrum.md) |

另外，仓库验证了非闭曲线中存在非直线的完整平移解。[开放曲线平移解](OpenTranslators/)

## 已有文献

Kemmochi 与 Miura、以及 Miura 的后续论文，分别处理带边界的开放曲线的迁移。上述两个闭曲线项目给出了不同初始曲线与演化条件下的证明。[2024 年论文](https://doi.org/10.1016/j.matpur.2024.02.003) · [2025 年论文](https://doi.org/10.1093/imrn/rnaf148)

Andrews 与 Wheeler 的预印本证明了无穷多个几何上不同的自相似膨胀解。Novaga 的预印本证明了当初始曲线满足 $L\int k^2\,ds\le 4\pi^2+8/3$ 时，整条曲线无法越过直线。[膨胀解](https://arxiv.org/abs/2601.21227) · [小能量条件下的非迁移](https://arxiv.org/abs/2611.07242)

[项目历次核验记录](STATUS.txt)
