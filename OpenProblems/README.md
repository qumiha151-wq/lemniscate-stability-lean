# Miura–Wheeler 论文中的公开问题

表中 $U=L\int k^2\,ds$，其中 $L$ 是曲线长度，$k$ 是曲率。各问题各有独立证明入口。[原论文第 1.2 节](https://arxiv.org/html/2404.12619v3#S1.SS2)

| 公开问题 | 结论和证明范围 | 入口 |
| --- | --- | --- |
| 伯努利双扭线稳定性 | 已有证明保存在仓库根目录。 | [原有 Lean 证明](../Lemniscate.lean) |
| 弧长质心能否逃向无穷远？ | 能。已用 Lean 验证一条光滑闭曲线，其弧长质心趋向无穷远。 | [验证记录](CentroidEscape/FullVerification.txt) |
| 闭曲线在自由弹性流下能否整体越过一条直线？ | 有计算机辅助的正例，独立复算覆盖全部 454 个时间半段。Lean 已核验具体初始曲线及其真实角度方程；贯穿全部时间段的误差控制仍在形式化。 | [例子和复算](Migration/Research/UnforcedFlow/IndependentInteger/README.md) |
| 带正长度惩罚的闭曲线能否整体迁移？ | 每个正惩罚系数均有计算机辅助的正例。缩放与部分误差估计已通过 Lean。 | [证明与初值](PenalizedMigration/Research/ExplicitPenalty/README.md) |
| 哪些闭曲线会自相似地演化？ | 完整分类仍开放。Lean 已证明 $U\le112$ 时只能是绕行一次的圆。转数为 $+1$ 或 $-1$ 时，这一分类覆盖 $U\le(57069/5000)\pi^2$。 | [低能量分类](SolitonClassification/Research/LowBending/ZeroTurnCalibration.md) |
| 闭曲线长度是否都满足四次根上界？ | 一般情形仍开放。书面证明还覆盖一类初始弯曲能量可任意大的非对称曲线。Lean 已证明 $U(0)\le112$ 足以推出上界，初始转数为 $+1$ 或 $-1$ 时允许 $U(0)\le(57069/5000)\pi^2$。 | [长度定理](LengthGrowth/Research/CalibratedLength/CalibratedLength.md) |

<details>
<summary>展开每个项目的定理、适用条件和逐项核验记录</summary>

| 公开问题 | 当前结果 | 证明与核验 |
| --- | --- | --- |
| 伯努利双扭线的稳定性 | 已有证明保存在仓库根目录。 | [原有 Lean 项目](../Lemniscate.lean) |
| 弧长质心能否逃向无穷远？ | 能。存在一条光滑闭自由弹性流，其弧长质心的横坐标趋于正无穷。具体例子的存在性已获完整 Lean 核验。 | [质心逃逸的验证记录](CentroidEscape/FullVerification.txt) |
| 闭曲线能否在自由弹性流下整体迁移到直线另一侧？ | 能。计算机辅助证明给出一个闭曲线例子。独立复算覆盖全部 454 个时间段和 3312 个频带：初始时整条曲线低于直线 $y=0.225$，后来整条曲线高于它，竖直间隔至少为 0.01065625。Lean 已核验逐段误差累计和谱估计中的舍入误差传播。角方程的短时间存在性、唯一性和初值连续依赖已通过 Lean。完整演化仍使用书面分析与外部计算。第 164 至 226 段的九个输入场均已从原始系数获得 Lean 核验。对最后六个物理半段，将弧长按实际周长归一化后，只要角度的前三阶空间导数满足指定误差界，Lean 已证明真实浸入曲线的积分估计拥有正余量。从满足所述坐标条件的光滑弹性流到各傅里叶系数演化方程的推导也已通过 Lean。 Lean 已从任意材料坐标下的实际弹性流推出完整的角度积分方程，初值只需转数为零。物理方程只在时间区间内部使用，只需曲线在闭时间区间上单侧光滑。第 209 至 226 段的全部矩阵和其中 30 个活动半段的曲率扰动估计已有核验。具体例子的 500 项初始数据、闭合性、正则性和闭合修正后的起始角度也已通过 Lean。 | [迁移证明](Migration/Research/UnforcedFlow/CertifiedMigration.md) · [独立复算与两端位置](Migration/Research/UnforcedFlow/IndependentInteger/README.md) · [舍入误差的 Lean 证明](Migration/Research/UnforcedFlow/RiccatiForm/RoundingProof.md) · [真实曲线的误差累计](Migration/Research/UnforcedFlow/ClockJacobiTransport.md) · [各时间段的接续证明](Migration/Research/UnforcedFlow/RestartComparison.md) · [连续 27 段的输入核验](Migration/Research/UnforcedFlow/RiccatiForm/Source200to223.md) · [最后一段的完整谱估计](Migration/Research/UnforcedFlow/RiccatiForm/RawMatrix226.md) · [新增 24 段的原始系数核验](Migration/Research/UnforcedFlow/RiccatiForm/Source176to199.md) · [51 段的周期积分与剩余条件](Migration/Research/UnforcedFlow/RiccatiForm/ZeroSpectrum.md) · [连续 57 段的输入及 7 段的矩阵交叉项](Migration/Research/UnforcedFlow/RiccatiForm/Source170to175.md) · [从初始切线方向开始的局部演化](Migration/Research/UnforcedFlow/RestartDuhamel.md) · [真实曲线的角度演化](Migration/Research/UnforcedFlow/ElasticAngleIdentification.md) · [给定初始角度后的短时间唯一性](Migration/Migration/RestartGaugeEndpoint.lean) · [连续 63 段的输入](Migration/Research/UnforcedFlow/RiccatiForm/Source164to169.md) · [最后七段的完整矩阵与六个物理半段的估计](Migration/Research/UnforcedFlow/RiccatiForm/RescaledSuffix.md) · [从实际曲线到傅里叶方程](Migration/Research/UnforcedFlow/ActualAngularEvolution.md) · [18 段原始矩阵核验](Migration/Research/UnforcedFlow/RiccatiForm/PhysicalSegment209to226.md) · [具体初值与角度](Migration/Research/UnforcedFlow/ReferenceLaunch.md) |
| 带正长度惩罚的闭曲线能否整体迁移？ | 能。对每个正惩罚系数，计算机辅助证明都给出了具体初值。真实曲线的缩放，以及长度惩罚对法向变分能量的贡献，已通过 Lean。逐段演化仍使用分析推导与外部计算。 | [初值与验证](PenalizedMigration/Research/ExplicitPenalty/README.md) · [惩罚项的能量估计](PenalizedMigration/Research/ExplicitPenalty/JacobiPenalty.md) |
| 哪些闭曲线会自相似地演化？ | **全局分类仍未解决。** 现在有一条低能量分类定理。设尺度不变的弯曲能量为 $U=L\int k^2\,ds$。在 $U$ 不超过闭曲线发生自交所需的最低能量（约 112.44）时，闭合自相似解只能是绕行一次的圆。文稿包含等号情形。对任意转数，Lean 已从曲线的自相似方程证明，当 $U\le112$ 时，曲线是绕行一次的圆。对转数为 $+1$ 或 $-1$ 的曲线，Lean 已将这一结论证明到 $U\le(57069/5000)\pi^2$（约 112.65），含等号。对转数为零的曲线，从 112 到自交能量阈值的最后一段仍使用书面证明。 已验证无穷多个闭合膨胀解，并在伯努利双扭线和另外五个解附近得到局部分类。四个指定参数区间中，转数分别为 +1、−1、+2、−2 的闭合解已通过 Lean。对正膨胀率、曲率非常数的相似解，任一点的曲率及其前八阶弧长导数可确定带标记点的轨道，精确到定向刚体运动。对任意给定的光滑闭合平面浸入，Lean 已证明一个六阶曲率行列式处处为零，当且仅当该曲线是正膨胀率的自相似解。这个判据也涵盖重复绕行的圆。另有一个 50 重旋转对称的例子，其最短闭合周期内切线顺时针转 51 圈。存在性证明结合区间算术与微分方程估计，Lean 核验了其中的代数结论。 书面证明表明，每个最低能量的非圆解恰有一个横截自交点。Lean 证明了每个叶片占总长度和总弯曲能量的比例均在 45% 至 55% 之间。其形状的唯一性仍开放。 | [无穷族](SolitonClassification/SolitonClassification/ZeroAngleClosedFamilies.lean) · [局部分类](SolitonClassification/Research/BernoulliReturnClassification/TrappedProfiles.md) · [闭合解核验](SolitonClassification/Research/FourAxisReplay/FourAxisReplay.md) · [八阶识别定理](SolitonClassification/Research/LocalParameterRigidity/SharpEightJet.md) · [六阶曲率判据](SolitonClassification/Research/LocalParameterRigidity/SixthOrderRecognition.md) · [闭曲线的单行列式判据](SolitonClassification/Research/LocalParameterRigidity/ClosedCurveDeterminant.md) · [反曲点处的四个初值](SolitonClassification/Research/InflectionSection/InflectionModuli.md) · [50 重旋转对称的例子](SolitonClassification/RotatingCertificate/RationalRotationFifty/FiftyBlockRotation.md) · [绕中心一圈与切线转 51 圈](SolitonClassification/RotatingCertificate/FiftyRotationAnnulus/AnnulusAndCentreWinding.md) · [低能量分类及其形式化范围](SolitonClassification/Research/LowBending/OneTurnThreshold.md) · [任意转数下的低能量圆刚性](SolitonClassification/SolitonClassification/JointAllTurnsRigidity.lean) · [单圈转数的显式圆参数式](SolitonClassification/SolitonClassification/NashCircleGenerators.lean) · [任意转数且能量至多 112](SolitonClassification/SolitonClassification/ZeroTurnCircleRigidity.lean) · [最低能量非圆解的交点与两叶](SolitonClassification/Research/LowBending/SingleCrossing.md) |
| 每条光滑闭自由弹性流的长度都满足 $L(t)=O(t^{1/4})$ 吗？ | **一般情形仍未解决。** 已证明两类初值满足四次根上界：第一类只要求初始能量 $U(0)\le112$。若初始转数为 $+1$ 或 $-1$，允许 $U(0)\le(57069/5000)\pi^2$，含等号。这两个判据已从原始参数曲线获得完整 Lean 核验。另一类是曲率具有足够多重复单元且每个单元的弯曲能量满足文稿中的界。第二类允许整条曲线的归一化弯曲能量任意大。Lean 已验证对称曲率的长度估计，文稿用流的唯一性证明对称性从初始时刻一直保持。另有曲率频谱条件可推出长度上界；对满足文中曲率梯度衰减条件的实际几何流，相应的长度与能量估计已经通过 Lean。 对初始径向函数及其一阶傅里叶加权范数足够小的曲线，书面证明给出了四次根增长的精确首项。此类包含无对称性、初始弯曲能量任意大的简单曲线。 | [长度增长项目](LengthGrowth/STATUS.txt) · [切向频谱的时间估计](LengthGrowth/Research/TangentSpectrum/TimeAction/SignedBandAction.md) · [两个能量同时增长的例子](LengthGrowth/Research/TangentSpectrum/SimultaneousGrowth/SimultaneousTangentProductGrowth.md) · [由法向速度判定长度上界](LengthGrowth/Research/TangentSpectrum/TimeAction/SimilarityRate.md) · [旋转对称初值与圆收敛](LengthGrowth/Research/RotationalCells/RotationalBasin.md) · [曲率频谱与长度增长](LengthGrowth/Research/CriticalCurvatureSpectrum/CriticalCurvatureSpectrum.md) · [带对数因子的四次根估计及其适用条件](LengthGrowth/Research/CriticalCurvatureSpectrum/ForceAtTheRMSFrequency.md) · [从初始能量和转数推出长度上界](LengthGrowth/Research/NashLengthBarrier/NashLengthBarrier.md) · [任意转数的初始能量界 112](LengthGrowth/Research/CalibratedLength/CalibratedLength.md) · [径向初值的条件与形式化范围](LengthGrowth/Research/RadialWienerBasin/RadialWienerBasin.md) |

</details>

另外，仓库验证了非闭曲线中存在非直线的完整平移解。[开放曲线平移解](OpenTranslators/)

## 已有文献

Kemmochi 与 Miura、以及 Miura 的后续论文，分别处理带边界的开放曲线的迁移。上述两个闭曲线项目给出了不同初始曲线与演化条件下的证明。[2024 年论文](https://doi.org/10.1016/j.matpur.2024.02.003) · [2025 年论文](https://doi.org/10.1093/imrn/rnaf148)

Andrews 与 Wheeler 的预印本证明了无穷多个几何上不同的自相似膨胀解。Novaga 的预印本证明了当初始曲线满足 $L\int k^2\,ds\le 4\pi^2+8/3$ 时，整条曲线无法越过直线。[膨胀解](https://arxiv.org/abs/2601.21227) · [小能量条件下的非迁移](https://arxiv.org/abs/2611.07242)

[项目历次核验记录](STATUS.txt)
