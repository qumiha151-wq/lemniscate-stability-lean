# 专题与论文稿

[六个问题](README.md) · [四页 PDF](Results.zh.pdf) · [验收清单](Completion.zh.md) · [核验范围](Verification.zh.md) · [历史记录](#历史记录)

表中列出专题导读、原稿和 Lean 入口。折叠栏保留补充推导及早期计算，部分旧稿只核验了其中的若干步骤。原稿与现行定理的对应以[验收清单](Completion.zh.md)为准。

[双扭线稳定性](#双扭线稳定性) · [自相似解的分类](#自相似解的分类) · [能级和形状刚性](#能级和形状刚性) · [旋转与高应力](#旋转与高应力) · [长度增长](#长度增长) · [质心逃逸](#质心逃逸) · [整体迁移](#整体迁移) · [简单闭曲线迁移的辅助定理](#简单闭曲线迁移的辅助定理)

## 双扭线稳定性

| 主题 | 资料 |
| --- | --- |
| 多重覆盖的谱隙 | [中文导读](LemniscateSpectrum/README.zh.md) · [英文证明](LemniscateSpectrum/LemniscateSpectrum.tex) · [独立 Lean 项目](LemniscateSpectrum/README.md) |

<details>
<summary>补充资料与早期证明（3 项）</summary>

- [谱定理](LemniscateSpectrum/LemniscateSpectrum/Theorem.lean)
- [原有 Lean 证明](../Lemniscate.lean)
- [一次覆盖的吸引域](LengthGrowth/Research/BernoulliBall/BernoulliBall.md)

</details>

## 自相似解的分类

| 主题 | 资料 |
| --- | --- |
| 规范参数与解析返回条件 | [中文导读](SolitonClassification/Research/Analytic/README.zh.md) · [英文证明](SolitonClassification/Research/Analytic/Analytic.tex) · [有向解](SolitonClassification/SolitonClassification/ArcAnswer.lean) · [图形分类](SolitonClassification/SolitonClassification/ArcConclusion.lean) · [核验记录](SolitonClassification/Research/Analytic/verification.json) |
| 镜像观测与有限分支 | [中文说明](SolitonClassification/Research/Extensions/README.zh.md) · [时间序列](SolitonClassification/SolitonClassification/Extensions/Mirrors.lean) · [四维投影](SolitonClassification/SolitonClassification/Extensions/Projection.lean) |
| 圆与双扭线的唯一编号 | [公式与导读](SolitonClassification/Research/Examples/README.zh.md) · [圆](SolitonClassification/SolitonClassification/Extensions/CircleCodes.lean) · [双扭线](SolitonClassification/SolitonClassification/Extensions/BernoulliCodes.lean) · [物理坐标](SolitonClassification/SolitonClassification/Extensions/Examples.lean) |
| 有理多项式判据 | [中文导读](SolitonClassification/Research/Parameters/README.zh.md) · [英文证明](SolitonClassification/Research/Parameters/Parameters.tex) · [Lean 总定理](SolitonClassification/SolitonClassification/MomentAnswer.lean) · [核验记录](SolitonClassification/Research/Parameters/verification.json) |
| 解析族与去重 | [中文说明](SolitonClassification/Research/Families/README.zh.md) · [英文证明](SolitonClassification/Research/Families/Families.tex) · [Lean 总定理](SolitonClassification/SolitonClassification/Families/Theorem.lean) |
| 有界长度下的有限分块 | [中文导读](SolitonClassification/Research/Preparation/README.zh.md) · [英文证明](SolitonClassification/Research/Preparation/Preparation.tex) · [Lean 总定理](SolitonClassification/SolitonClassification/Preparation/Theorem.lean) |
| 等能分类和能量谱 | [中文导读](SolitonClassification/Research/Moduli/README.zh.md) · [英文证明](SolitonClassification/Research/Moduli/Moduli.tex) · [Lean 总定理](SolitonClassification/SolitonClassification/Moduli/Theorem.lean) |
| 交点估计与有限采样 | [中文导读](SolitonClassification/Research/Contact/README.zh.md) · [英文证明](SolitonClassification/Research/Contact/Contact.tex) · [Lean 主定理](SolitonClassification/SolitonClassification/Contact/Theorem.lean) |

## 能级和形状刚性

| 主题 | 资料 |
| --- | --- |
| 单覆盖圆与双扭线 | [中文导读](SolitonClassification/Research/Minimum/README.zh.md) · [英文证明](SolitonClassification/Research/Minimum/Minimum.tex) · [Lean 主定理与两条显式曲线](SolitonClassification/SolitonClassification/Minimum/Theorem.lean) |
| 第三能级的存在性 | [中文导读](SolitonClassification/Research/Third/README.zh.md) · [英文证明](SolitonClassification/Research/Third/Third.tex) · [Lean 总定理](SolitonClassification/SolitonClassification/Third/Theorem.lean) |
| 非零转数直到二重圆 | [中文导读](SolitonClassification/Research/OneTurn/README.zh.md) · [英文证明](SolitonClassification/Research/OneTurn/Proof.md) · [耗散与第三能级](SolitonClassification/SolitonClassification/OneTurn/DoubleCircle.lean) |
| 转数为零的低能解 | [中文导读](SolitonClassification/Research/Turning/README.zh.md) · [英文证明](SolitonClassification/Research/Turning/Turning.tex) · [Lean 分类定理](SolitonClassification/SolitonClassification/Turning/Theorem.lean) |
| 两段转向判据 | [中文导读](SolitonClassification/Research/Paired/README.zh.md) · [英文证明](SolitonClassification/Research/Paired/Paired.tex) · [Lean 定理](SolitonClassification/SolitonClassification/Paired/Theorem.lean) |
| 经过中心的拐点 | [中文说明](SolitonClassification/Research/Endpoint/README.zh.md) · [九页证明](SolitonClassification/Research/Endpoint/Endpoint.tex) · [主定理](SolitonClassification/SolitonClassification/Endpoint/Theorem.lean) |
| 图像刚性 | [中文说明](SolitonClassification/Research/ImageRigidity/README.zh.md) · [八页证明](SolitonClassification/Research/ImageRigidity/ImageRigidity.tex) · [等价定理](SolitonClassification/SolitonClassification/ImageRigidity/Theorem.lean) |
| 双扭线附近的返回角 | [中文说明](SolitonClassification/Research/HillReturn/README.zh.md) · [证明](SolitonClassification/Research/HillReturn/HillReturn.tex) · [主定理](SolitonClassification/SolitonClassification/HillReturn/Theorem.lean) |
| 非圆解的双向弯曲 | [中文导读](SolitonClassification/Research/Threshold/README.zh.md) · [四页证明](SolitonClassification/Research/Threshold/Excursions.tex) · [Lean 定理](SolitonClassification/SolitonClassification/Threshold/Curves.lean) |

## 旋转与高应力

| 主题 | 资料 |
| --- | --- |
| 全局旋转率 | [中文说明](SolitonClassification/Research/Pitch/README.zh.md) · [六页证明](SolitonClassification/Research/Pitch/Pitch.tex) · [主定理](SolitonClassification/SolitonClassification/Pitch/Theorem.lean) |
| 指定区间内的旋转参数 | [可数稠密性与双侧聚点](SolitonClassification/Research/PitchDensity/README.zh.md) · [闭合代价](SolitonClassification/Research/BranchCost/README.zh.md) · [无理转角与圆环](SolitonClassification/Research/BranchAnnulus/README.zh.md) |
| 固定能量上界下的全部旋转参数 | [有限区间与解析族](SolitonClassification/Research/PitchSpectrum/README.zh.md) · [统一间隙与极限](SolitonClassification/Research/PitchAttainment/README.zh.md) · [过同一极限点的解析弧](SolitonClassification/Research/ZeroPitchArc/README.zh.md) |
| 大应力下的旋转率衰减 | [中文说明](SolitonClassification/Research/Decay/README.zh.md) · [八页证明](SolitonClassification/Research/Decay/Decay.tex) · [主定理](SolitonClassification/SolitonClassification/Decay/Theorem.lean) · [正应力下界与指数衰减](SolitonClassification/Research/PitchLimit/README.zh.md) · [相位平均与任意阶矩](SolitonClassification/Research/MomentBound/README.zh.md) |
| 曲率、应力与最远距离 | [中文说明](SolitonClassification/Research/Radius/README.zh.md) · [七页证明](SolitonClassification/Research/Radius/Radius.tex) · [主定理](SolitonClassification/SolitonClassification/Radius/Theorem.lean) · [局部应力估计](SolitonClassification/Research/LocalStress/README.zh.md) |
| 高应力下的极限形状 | [中文说明](SolitonClassification/Research/Limits/README.zh.md) · [径向运动](SolitonClassification/Research/Radial/README.zh.md) · [穿越与拼接](SolitonClassification/Research/Chain/README.zh.md) · [周期求和](SolitonClassification/Research/Duration/README.zh.md) · [奇偶性与变差](SolitonClassification/Research/Cyclic/README.zh.md) |
| 高应力曲线的嵌入性 | [局部间距和三个判据](SolitonClassification/Research/Loops/README.zh.md) · [转数与嵌入性](SolitonClassification/Research/TurningLaw/README.zh.md) · [支撑周期与半圈条件](SolitonClassification/Research/SupportLaw/README.zh.md) |
| 短周期与相位方程 | [三变量方程与平均化](SolitonClassification/Research/PhaseField/README.zh.md) · [圆形极限的周期限制](SolitonClassification/Research/Multiple/README.zh.md) · [任意支撑周期的五项下界](SolitonClassification/Research/SupportFloor/README.zh.md) |
| 椭圆的轴比和角度 | [振子矩和轴比方程](SolitonClassification/Research/Oscillator/README.zh.md) · [二阶漂移与周期积分](SolitonClassification/Research/SecondDrift/README.zh.md) · [旋转误差与极限积分](SolitonClassification/Research/MixedFlux/README.zh.md) |
| 直径极限的构造 | [主定理](SolitonClassification/Research/DiameterTheorem/README.zh.md) · [完整构造](SolitonClassification/Research/DiameterLimit/README.zh.md) · [往返路径](SolitonClassification/Research/WholePath/README.zh.md) · [计数误差](SolitonClassification/Research/WaveCount/README.zh.md) · [横向极限](SolitonClassification/Research/SignedTransverse/README.zh.md) |
| 有界转角下的应力间隙 | [主定理与原曲线版本](SolitonClassification/Research/StressGapLaw/README.zh.md) · [最近半周的精确偏差](SolitonClassification/Research/AngleGap/README.zh.md) |
| 应力间隙的证明步骤 | [极限圆周上的四次矩](SolitonClassification/Research/CircleReduction/README.zh.md) · [中间尺度的校正方程](SolitonClassification/Research/DrivenFlow/README.zh.md) · [最小应力附近的误差](SolitonClassification/Research/UniformErrors/README.zh.md) · [定向判据](SolitonClassification/Research/SignedRatioLaw/README.zh.md) · [零转角上界](SolitonClassification/Research/ZeroTurnBound/README.zh.md) · [整周期极限](SolitonClassification/Research/MomentVariation/README.zh.md) · [极限圆与角导数](SolitonClassification/Research/AngularDriftLaw/README.zh.md) |
| 二阶复能量 | [旋转外力](SolitonClassification/Research/RotatingForce/README.zh.md) · [三次校正与返回公式](SolitonClassification/Research/ThirdHarmonicLaw/README.zh.md) · [实际漂移](SolitonClassification/Research/MeasuredDrift/README.zh.md) |
| 从拐点数到转角 | [任意支撑周期的二阶转角](SolitonClassification/Research/RotationLaw/README.zh.md) · [有界转角公式与最小应力的反推](SolitonClassification/Research/BoundedAngle/README.zh.md) |
| 高频反射构造 | [光滑平均与参数导数](SolitonClassification/Research/SmoothAveraging/README.zh.md) · [从极限单根求精确根](SolitonClassification/Research/SmoothShooting/README.zh.md) · [第一个反射条件](SolitonClassification/Research/FirstShooting/README.zh.md) · [精确端点角与两支解](SolitonClassification/Research/TurnSelection/README.zh.md) |
| 整个轴比区间上的反射解 | [统一解族与各阶导数](SolitonClassification/Research/CompactBranch/README.zh.md) · [实际转角的精确根数](SolitonClassification/Research/FiniteAngles/README.zh.md) |
| 自交计数的返回映射 | [分数波位移](SolitonClassification/Research/FractionalStep/README.zh.md) · [二阶中点公式](SolitonClassification/Research/HalfWave/README.zh.md) · [两个半波的比较](SolitonClassification/Research/TwoLaunches/README.zh.md) · [含应力角的返回映射](SolitonClassification/Research/LiftedReturn/README.zh.md) |
| 原曲线取样 | [取样与横截性](SolitonClassification/Research/CurveSamples/README.zh.md) · [半波平均量](SolitonClassification/Research/HalfAverages/README.zh.md) |
| 相反相位的分离 | [相反相位](SolitonClassification/Research/OppositeWaves/README.zh.md) · [纵向系数](SolitonClassification/Research/WaveBoundary/README.zh.md) · [实际位置差](SolitonClassification/Research/SignedSeparation/README.zh.md) |
| 局部交点 | [半波内的候选交点](SolitonClassification/Research/CellGeometry/README.zh.md) · [局部交点判据](SolitonClassification/Research/GraphCrossing/README.zh.md) · [实际弧段极限](SolitonClassification/Research/ArcConvergence/README.zh.md) · [相反相位交点](SolitonClassification/Research/OppositeCrossing/README.zh.md) |
| 全局计数 | [各次返回的局部交点](SolitonClassification/Research/EachReturn/README.zh.md) · [排除无界相位偏移](SolitonClassification/Research/LongOffsets/README.zh.md) · [按圈分区](SolitonClassification/Research/StripLimits/README.zh.md) · [整周期的逐区间结论](SolitonClassification/Research/UniformGrid/README.zh.md) · [几何交点](SolitonClassification/Research/CollisionCount/README.zh.md) · [交角极限](SolitonClassification/Research/AngleLaw/README.zh.md) · [小交角双点数](SolitonClassification/Research/NarrowCount/README.zh.md) |
| 不假设镜面对称的周期 | [互素性和旋转群阶数](SolitonClassification/Research/PrimitivePeriods/README.zh.md) · [整圈极限](SolitonClassification/Research/WholeOutline/README.zh.md) · [约化方程与有限周期判据](SolitonClassification/Research/ReducedReturn/README.zh.md) · [单点返回与支撑周期](SolitonClassification/Research/WaveReturn/README.zh.md) · [公因子与支撑周期](SolitonClassification/Research/AllDivisors/README.zh.md) |
| 镜面对称的形状计数 | [恰好三种形状](SolitonClassification/Research/ThreeShapes/README.zh.md) · [三个代表](SolitonClassification/Research/ThreeLower/README.zh.md) · [长周期类穷尽](SolitonClassification/Research/LongExhaustion/README.zh.md) |
| 由几何数据确定射击参数 | [半个几何周期](SolitonClassification/Research/GeometricHalf/README.zh.md) · [实测曲线到射击方程](SolitonClassification/Research/PhysicalFlight/README.zh.md) · [两种极限](SolitonClassification/Research/ParameterLimits/README.zh.md) |
| 从曲率识别图像 | [系数与镜面判据](SolitonClassification/Research/IntrinsicGenerator/README.zh.md) · [图像对称与旋转群](SolitonClassification/Research/RotationGroup/README.zh.md) |
| 镜面对称与标记 | [四种标记的精确端点](SolitonClassification/Research/MirrorAxes/README.zh.md) · [最短闭合与拐点](SolitonClassification/Research/SignedClosures/README.zh.md) · [实际应力与曲率](SolitonClassification/Research/MarkedStress/README.zh.md) · [最短支撑周期](SolitonClassification/Research/SupportMarks/README.zh.md) · [两条非相似曲线](SolitonClassification/Research/SeparateMarks/README.zh.md) |
| 从弧段到曲线 | [全局反射与有理转角](SolitonClassification/Research/GlobalReflection/README.zh.md) · [闭合纯膨胀子与精确计数](SolitonClassification/Research/PhysicalReturns/README.zh.md) · [最小周期、嵌入性和同计数双支](SolitonClassification/Research/FirstReturn/README.zh.md) · [相似变换下的有限交集](SolitonClassification/Research/DistinctImages/README.zh.md) |
| 极限形状与可达性 | [任意内点应力比与转角下界](SolitonClassification/Research/AllRatios/README.zh.md) · [椭圆的位置与一致收敛区间](SolitonClassification/Research/EllipseImage/README.zh.md) · [整周期的椭圆和圆环极限](SolitonClassification/Research/WholeImages/README.zh.md) · [实际缩放弧长与导数间隙](SolitonClassification/Research/ArcEllipse/README.zh.md) |
| 按应力区分闭合解 | [非圆极限的轴比](SolitonClassification/Research/Eccentric/README.zh.md) · [圆形附近的积分判据](SolitonClassification/Research/Response/README.zh.md) · [双拐点与选定轴比](SolitonClassification/Research/AxisChoice/README.zh.md) |
| 双拐点支撑周期 | [完整有向分类](SolitonClassification/Research/AngleClass/README.zh.md) · [实解析分支](SolitonClassification/Research/CycleGraph/README.zh.md) · [有理转角与无自交曲线](SolitonClassification/Research/RealCycle/README.zh.md) · [由拐点数和转数估计应力](SolitonClassification/Research/ShortLaw/README.zh.md) |
| 拐点数与弧段估计 | [周期极限与双侧界](SolitonClassification/Research/Inflections/README.zh.md) · [任意弧段的三项误差](SolitonClassification/Research/ArcEstimates/README.zh.md) · [完整支撑周期的精确计数](SolitonClassification/Research/PhasePeriod/README.zh.md) |
| 闭合周期的长度与能量 | [长度下界与取等条件](SolitonClassification/Research/Period/README.zh.md) · [能量与乘积](SolitonClassification/Research/Bending/README.zh.md) · [长度差](SolitonClassification/Research/Deficit/README.zh.md) · [椭圆公式与统一上界](SolitonClassification/Research/Ellipse/README.zh.md) |
| 自动镜面对称性（研究设想） | [原稿](SolitonClassification/Research/HighStress/MultiplePass.md)只验证了部分估计。[已证的三种形状](SolitonClassification/Research/ThreeShapes/README.zh.md)保留镜面对称假设。 |
| 旋转膨胀解研究稿 | [构造](SolitonClassification/Research/HighStress/RotatingRadialWave.md) · [长度接近最短的范围](SolitonClassification/Research/HighStress/NearMinimumClassification.md) · [从负无穷远到正无穷远的 Lean 符号定理](SolitonClassification/SolitonClassification/IncomingSign.lean) · [旋转与最短长度合并稿](SolitonClassification/Research/HighStress/RotatingExpanders.tex) · [高应力三种形状合并稿](SolitonClassification/Research/HighStress/HighStressClassification.tex) |
| 旋转膨胀解的形式化 | [主定理](SolitonClassification/Research/RotatingExpanders/README.zh.md) · [分步证明](SolitonClassification/Research/RotatingFamily/README.zh.md) · [拐点数与渐近公式](SolitonClassification/Research/EvenRotations/README.zh.md) |
| 长度接近下界 | [核验索引](SolitonClassification/Research/LengthExcess/README.zh.md) · [对数修正](SolitonClassification/Research/HighStress/LogarithmicLength.md) · [近等号分类](SolitonClassification/Research/HighStress/NearMinimumClassification.md) |
| 近最短闭解的分类 | [分类步骤](SolitonClassification/Research/NearMinimum/README.zh.md) · [转数公式](SolitonClassification/Research/WindingLaw/README.zh.md) |
| 近最短长度与闭周期余项 | [最优系数](SolitonClassification/Research/SharpLength/README.zh.md) · [两族的最终分类](SolitonClassification/Research/NearMinimumClassification/README.zh.md) · [闭合周期](SolitonClassification/Research/PhysicalPeriodBounds/README.zh.md) · [最大半径](SolitonClassification/Research/UniformRadius/README.zh.md) |

<details>
<summary>补充资料与早期证明（38 项）</summary>

- [三种形状、自交点数与退化极限](SolitonClassification/Research/HighStress/ThreeShapes.tex)
- [闭合膨胀曲线的椭圆极限](SolitonClassification/Research/HighStress/EllipticLimits.tex)
- [最低能量非圆自相似解的唯一性](SolitonClassification/Research/BernoulliComparison/LeastNoncircle.md)
- [单次穿越](SolitonClassification/Research/HighStress/SinglePass.md)
- [无最低应力假设的锐界](SolitonClassification/Research/HighStress/DiameterChains.md)
- [镜面对称分类](SolitonClassification/Research/HighStress/ThreeShapes.md)
- [自交点数](SolitonClassification/Research/HighStress/CrossingCount.md)
- [线段极限](SolitonClassification/Research/HighStress/RadialWave.md)
- [椭圆极限](SolitonClassification/Research/HighStress/SelectedEccentricity.md)
- [转角相同的不同形状](SolitonClassification/Research/HighStress/AngleSplitting.md)
- [旋转的普适上界](SolitonClassification/Research/HighStress/UniversalPitch.md)
- [相位选取及对称性判据的 Lean 证明](SolitonClassification/Research/BernoulliComparison/AngleProfile.md)
- [半周期镜面对称](SolitonClassification/Research/BernoulliComparison/HalfShiftSymmetry.md)
- [不要求对称的角度估计](SolitonClassification/Research/BernoulliComparison/PeriodicAngleModes.md)
- [排除旋转的解析证明](SolitonClassification/Research/BernoulliComparison/AnalyticRotation.md)
- [中心拐点的解析证明](SolitonClassification/Research/BernoulliComparison/AnalyticCentered.md)
- [精确转角的 Lean 定理](SolitonClassification/Research/BernoulliComparison/ExactTurn.md)
- [两侧比较定理与 Lean 验证](SolitonClassification/Research/BernoulliComparison/GlobalCubicComparison.md)
- [双扭线的解析判据与 Lean 验证](SolitonClassification/Research/BernoulliComparison/BernoulliComparison.md)
- [无穷族](SolitonClassification/SolitonClassification/ZeroAngleClosedFamilies.lean)
- [局部分类](SolitonClassification/Research/BernoulliReturnClassification/TrappedProfiles.md)
- [闭合解核验](SolitonClassification/Research/FourAxisReplay/FourAxisReplay.md)
- [八阶识别定理](SolitonClassification/Research/LocalParameterRigidity/SharpEightJet.md)
- [六阶曲率判据](SolitonClassification/Research/LocalParameterRigidity/SixthOrderRecognition.md)
- [闭曲线的单行列式判据](SolitonClassification/Research/LocalParameterRigidity/ClosedCurveDeterminant.md)
- [反曲点处的四个初值](SolitonClassification/Research/InflectionSection/InflectionModuli.md)
- [50 重旋转对称的例子](SolitonClassification/RotatingCertificate/RationalRotationFifty/FiftyBlockRotation.md)
- [绕中心一圈与切线转 51 圈](SolitonClassification/RotatingCertificate/FiftyRotationAnnulus/AnnulusAndCentreWinding.md)
- [低能量分类及其形式化范围](SolitonClassification/Research/LowBending/OneTurnThreshold.md)
- [任意转数下的低能量圆刚性](SolitonClassification/SolitonClassification/JointAllTurnsRigidity.lean)
- [单圈转数的显式圆参数式](SolitonClassification/SolitonClassification/NashCircleGenerators.lean)
- [任意转数且能量至多 112](SolitonClassification/SolitonClassification/ZeroTurnCircleRigidity.lean)
- [最低能量非圆解的交点与两叶](SolitonClassification/Research/LowBending/SingleCrossing.md)
- [小曲率带的几何定理](SolitonClassification/Research/LowBending/AlignedTurning.md)
- [具有中心拐点或旋转对称的解](SolitonClassification/Research/CenteredShooting/CenteredRotation.md)
- [低能量分类](SolitonClassification/Research/LowBending/ZeroTurnCalibration.md)
- [最低能量非圆形状的几何限制](SolitonClassification/Research/LowBending/LeastProfileGeometry.md)
- [旋转解在小曲率处必有局部缩短](SolitonClassification/Research/LowBending/RotatingShortening.md)

</details>

## 长度增长

| 主题 | 资料 |
| --- | --- |
| 光滑解的构造 | [Lean 总定理](LengthGrowth/LengthGrowth/ActualFlow/SmoothOutcome.lean) · [中文证明](LengthGrowth/Research/RotatingFront/SmoothFlowExample.md) · [独立项目](LengthGrowth/) · [公理核验](LengthGrowth/Research/Barrier/verification.json) |
| 流的拐点计数 | [四分之一弧](LengthGrowth/Research/QuarterZeros/README.zh.md) · [六个简单拐点](LengthGrowth/Research/SixFlow/README.zh.md) · [能量与最大曲率](LengthGrowth/Research/EnergyPeaks/README.zh.md) · [弧长分布](LengthGrowth/Research/AllTests/README.zh.md) · [Lean 定理](LengthGrowth/LengthGrowth/Inflections/SixInflections.lean) |
| 两个移动端点 | [速度的中心项与权重](LengthGrowth/Research/EndpointVelocity/README.zh.md) · [位移与极限](LengthGrowth/Research/EndDisplacement/README.zh.md) · [式 (7) 的线性部分](LengthGrowth/Research/LinearSystem/README.zh.md) |
| 任意转数的长度反例 | [联合极限定理](LengthGrowth/Research/AllTurnLimits/README.zh.md) · [每时刻六个简单拐点](LengthGrowth/Research/SixAllTurns/README.zh.md) · [能量与峰值](LengthGrowth/Research/AllTurnEnergy/README.zh.md) · [端点高度](LengthGrowth/Research/OuterHeight/README.zh.md) · [全弧位置](LengthGrowth/Research/ArcDisk/README.zh.md) |
| 双端曲线的反射与重构 | [角度与位置](LengthGrowth/Research/MovingAxis/README.zh.md) · [初始匹配](LengthGrowth/Research/EvolutionAxis/README.zh.md) · [反射闭曲线与增长率](LengthGrowth/Research/DrivenGrowth/README.zh.md) · [纯法向光滑流](LengthGrowth/Research/MaterialGrowth/README.zh.md) |
| 双端曲率的正时间正则性 | [余弦系数方程](LengthGrowth/Research/NeumannModes/README.zh.md) · [固定区间系统](LengthGrowth/Research/FixedNeumann/README.zh.md) · [空间光滑性](LengthGrowth/Research/NeumannSmoothing/README.zh.md) · [逐点方程](LengthGrowth/Research/NeumannClassical/README.zh.md) |
| 双端曲率的弱导数与换元 | [移动坐标下的演化式](LengthGrowth/Research/MovingEvolution/README.zh.md) · [空间截面](LengthGrowth/Research/ArmSections/README.zh.md) · [移动加权积分](LengthGrowth/Research/ArmMoments/README.zh.md) · [统一坐标](LengthGrowth/Research/CosineGrid/README.zh.md) · [余弦演化](LengthGrowth/Research/CosineEvolution/README.zh.md) |
| 双端演化的非线性方程 | [式 (7) 联立求解](LengthGrowth/Research/EquationSeven/README.zh.md) · [实际长度与初始闭合](LengthGrowth/Research/NonlinearLengths/README.zh.md) · [曲率方程展开](LengthGrowth/Research/FiveCoefficients/README.zh.md) · [加权乘积](LengthGrowth/Research/WeightedProducts/README.zh.md) |
| 双端演化的非线性估计 | [逐时曲率与斜率](LengthGrowth/Research/EveryTime/README.zh.md) · [原函数分解](LengthGrowth/Research/PrimitiveSplit/README.zh.md) · [坐标与差值](LengthGrowth/Research/CoordinateBounds/README.zh.md) · [原函数余项](LengthGrowth/Research/PrimitiveBoundsTime/README.zh.md) |
| 双端演化的初始约束 | [闭合量与导数](LengthGrowth/Research/SignedReadings/README.zh.md) · [联合线性系统](LengthGrowth/Research/ClosureSystem/README.zh.md) · [式 (6) 与更强的估计](LengthGrowth/Research/EquationSix/README.zh.md) · [非线性闭合](LengthGrowth/Research/NonlinearReadings/README.zh.md) · [独立误差](LengthGrowth/Research/StaticInputs/README.zh.md) |
| 双端截断估计 | [残差与速度](LengthGrowth/Research/SignedEstimate/README.zh.md) · [线性化之差](LengthGrowth/Research/OperatorEstimate/README.zh.md) · [整段式 (3)](LengthGrowth/Research/SignedComparison/README.zh.md) |
| 双端移动区间 | [联合校正](LengthGrowth/Research/CoupledWindows/README.zh.md) · [拼接方程](LengthGrowth/Research/ArmRegularity/README.zh.md) · [参考右逆](LengthGrowth/Research/PairedInverse/README.zh.md) · [截断线性化右逆](LengthGrowth/Research/PhysicalInverse/README.zh.md) |
| 双端演化的线性分析 | [共同权重](LengthGrowth/Research/EvenLines/README.zh.md) · [中心项和方向导数](LengthGrowth/Research/CenteredVariation/README.zh.md) · [整线定义域](LengthGrowth/Research/WholeLineDomain/README.zh.md) · [整线右逆](LengthGrowth/Research/CentralEvolution/README.zh.md) |
| 指定转数的双端闭合 | [反射轴与初始误差](LengthGrowth/Research/CommonAxis/README.zh.md) · [精确初值](LengthGrowth/Research/ExactClosure/README.zh.md) · [光滑初始曲线](LengthGrowth/Research/InitialLoops/README.zh.md) · [统一估计](LengthGrowth/LengthGrowth/TwoEnds/SmallClosure.lean) |
| 旋转剖面的零点 | [三个简单零点与扰动界](LengthGrowth/Research/ProfileZeros/README.zh.md) · [非对称扰动](LengthGrowth/Research/TwoSides/README.zh.md) · [双端反射](LengthGrowth/Research/DoubleCount/README.zh.md) · [Lean 定理](LengthGrowth/LengthGrowth/Inflections/ThreeCrossings.lean) |
| 单区间剖面 | [中文导读](LengthGrowth/Research/Barrier/README.zh.md) · [英文证明](LengthGrowth/Research/Barrier/Barrier.tex) · [剖面定理](LengthGrowth/LengthGrowth/Barrier/Theorem.lean) · [完整核验](LengthGrowth/LengthGrowth/Barrier/FlowAudit.lean) |
| 对数因子的几何来源 | [中文导读](LengthGrowth/Research/Winding/README.zh.md) · [英文证明](LengthGrowth/Research/Winding/Winding.tex) · [Lean 主定理](LengthGrowth/LengthGrowth/Winding/Theorem.lean) · [完整核验](LengthGrowth/LengthGrowth/Winding/AxiomAudit.lean) |
| 能量衰减与长度上界 | [中文导读](LengthGrowth/Research/Scale/README.zh.md) · [英文证明](LengthGrowth/Research/Scale/Scale.tex) · [Lean 结论](LengthGrowth/LengthGrowth/Scale/Intrinsic.lean) |
| 长弦与高频相位 | [原稿和分步核验](LengthGrowth/Research/LongChords/README.zh.md) · [共同子列](LengthGrowth/Research/MacroscopicPhase/README.zh.md) · [相位坐标](LengthGrowth/Research/OptimalVelocity/README.zh.md) · [长度恢复](LengthGrowth/Research/ActualRecovery/README.zh.md) |
| 应力穿过零点 | [原稿](LengthGrowth/Research/LongChords/PhaseThroughZeros.md) · [分项证明](LengthGrowth/Research/PhaseThroughZeros/README.zh.md) · [总定理](LengthGrowth/LengthGrowth/LongChords/ZeroConclusion.lean) |
| 两种极限形状与精确长度增长 | [中文导读](LengthGrowth/Bernoulli/Orientation.zh.md) · [合并英文稿](LengthGrowth/Research/NashDeficit/TwoShapes.tex) · [统一定理](LengthGrowth/Bernoulli/BernoulliFlow/TwoShapes.lean) · [低能量入口](LengthGrowth/Bernoulli/Entry.zh.md) · [静态耗散](LengthGrowth/Bernoulli/Contraction.zh.md) · [实际流的收缩](LengthGrowth/Bernoulli/Evolution.zh.md) · [原研究稿与核验范围](LengthGrowth/Research/NashDeficit/README.zh.md) |
| 趋圆判据 | [中文导读](LengthGrowth/Research/Threshold/README.zh.md) · [英文证明](LengthGrowth/Research/Threshold/Roundness.tex) · [Lean 总定理](LengthGrowth/LengthGrowth/Threshold/Theorem.lean) |
| 弹性力下界 | [中文导读](LengthGrowth/Research/Turning/README.zh.md) · [五页证明](LengthGrowth/Research/Turning/Turning.tex) · [曲线与流](LengthGrowth/LengthGrowth/Turning/Evolution.lean) |

<details>
<summary>补充资料与早期证明（29 项）</summary>

- [由有限表得到整条旋转轮廓](LengthGrowth/Research/RotatingFront/Matching.md)
- [任意转数的构造](LengthGrowth/Research/RotatingFront/AllTurning.md)
- [旋转轮廓](LengthGrowth/Research/RotatingFront/RotatingFront.md)
- [零转数的闭合演化](LengthGrowth/Research/RotatingFront/LogarithmicClosedFlow.md)
- [两个端点的增长定理](LengthGrowth/LengthGrowth/ActualFlow/TwoEndGrowth.lean)
- [从能量界到光滑收敛](LengthGrowth/Research/Smoothing/README.zh.md) · [任意阶估计](LengthGrowth/LengthGrowth/Smoothing/BarrierControl.lean)
- [二重圆能级以内的非零转数流](LengthGrowth/OneTurn/README.zh.md) · [精确系数](LengthGrowth/OneTurn/OneTurnFlow/Asymptotic.lean) · [固定圆的光滑极限](LengthGrowth/OneTurn/OneTurnFlow/RoundTheorem.lean)
- [惯性矩与四次根上界的等价性](LengthGrowth/Bernoulli/README.zh.md) · [双扭线比较判据](LengthGrowth/Bernoulli/BernoulliFlow/MomentCriterion.lean)
- [精确长度系数的 Lean 定理](LengthGrowth/LengthGrowth/ActualFlow/NashSharp.lean)
- [高频极限中的实际长度](LengthGrowth/Research/LongChords/LengthRecovery.md)
- [极限方程的椭圆定理](LengthGrowth/Research/LongChords/PhaseEllipses.md)
- [弦长判据](LengthGrowth/Research/LongChords/ChordLoss.md)
- [所有非零转数的 Lean 定理](LengthGrowth/LengthGrowth/ActualFlow/NashDeficitTurn.lean)
- [周期函数不等式](LengthGrowth/Research/NashDeficit/NashDeficit.md)
- [半径加权能量的等价判据](LengthGrowth/Research/ArclengthAveraging/CriticalRadius.md)
- [一般初值的幂次估计](LengthGrowth/Research/ArclengthAveraging/PowerBound.md)
- [四次根上界的等价条件](LengthGrowth/Research/ArclengthAveraging/CriticalScaleDissipation.md)
- [长度增长项目](LengthGrowth/STATUS.txt)
- [切向频谱的时间估计](LengthGrowth/Research/TangentSpectrum/TimeAction/SignedBandAction.md)
- [两个能量同时增长的例子](LengthGrowth/Research/TangentSpectrum/SimultaneousGrowth/SimultaneousTangentProductGrowth.md)
- [由法向速度判定长度上界](LengthGrowth/Research/TangentSpectrum/TimeAction/SimilarityRate.md)
- [旋转对称初值与圆收敛](LengthGrowth/Research/RotationalCells/RotationalBasin.md)
- [曲率频谱与长度增长](LengthGrowth/Research/CriticalCurvatureSpectrum/CriticalCurvatureSpectrum.md)
- [带对数因子的四次根估计及其适用条件](LengthGrowth/Research/CriticalCurvatureSpectrum/ForceAtTheRMSFrequency.md)
- [从初始能量和转数推出长度上界](LengthGrowth/Research/NashLengthBarrier/NashLengthBarrier.md)
- [任意转数的初始能量界 112](LengthGrowth/Research/CalibratedLength/CalibratedLength.md)
- [径向初值的条件与形式化范围](LengthGrowth/Research/RadialWienerBasin/RadialWienerBasin.md)
- [实际径向曲线的弧长](LengthGrowth/Research/RadialWienerBasin/RadialFieldLength.md)
- [径向弹性流的长度定理](LengthGrowth/Research/RadialWienerBasin/RadialFiniteForcing.md)
- [原始参数下的长度极限](LengthGrowth/Research/RadialWienerBasin/RadialIntrinsicBasin.md)
- [径向表示的端点延拓](LengthGrowth/Research/RadialWienerBasin/RadialEndpointChart.md)
- [排除径向坐标在有限端点首次失效](LengthGrowth/Research/RadialWienerBasin/RadialFirstLoss.md)

</details>

## 质心逃逸

| 主题 | 资料 |
| --- | --- |
| 无穷多条转数一的解 | [解析证明](CentroidEscape/Research/Radial/README.zh.md) · [英文稿](CentroidEscape/Research/Analytic/RadialCentroid.tex) · [质心系数与光滑流](CentroidEscape/Research/Radial/RadialCentroid/CentroidTheorem.lean) |
| 从两个位置到质心下界 | [中文导读](CentroidEscape/Research/Intrinsic/README.zh.md) · [十页英文证明](CentroidEscape/Research/Intrinsic/Intrinsic.tex) · [Lean 定理](CentroidEscape/CentroidEscape/Intrinsic/Solution.lean) · [原高精度证明](CentroidEscape/Research/Chords/README.zh.md) |

<details>
<summary>补充资料与早期证明（4 项）</summary>

- [Lean 总定理](CentroidEscape/CentroidEscape/ShortSolution.lean)
- [英文稿](CentroidEscape/Research/Chords/CentroidChord.tex)
- [旧版](CentroidEscape/FullVerification.txt)
- [渐近论证](CentroidEscape/Research/Analytic/RadialCentroid.md)

</details>

## 整体迁移

| 主题 | 资料 |
| --- | --- |
| 初始简单曲线的整体迁移 | [自由流](Migration/Research/EmbeddedMigration/README.zh.md) · [指定转数和长度](Migration/Research/FreeMigration/README.zh.md) · [有界长度惩罚区间](PenalizedMigration/Research/EmbeddedPenalty/README.zh.md) |
| 能量与迁移间隔 | [二次增长系数](Migration/Research/EnergySequence/README.zh.md) · [固定长度的自由流](Migration/Research/PrescribedEnergy/README.zh.md) · [带惩罚的短曲线](PenalizedMigration/Research/PenaltyEnergy/README.zh.md) |
| 两个尺度的极限 | [整圈最低高度的首项](Migration/Research/ExactMinimum/README.zh.md) · [自然方向、观察时刻与嵌入时间](Migration/Research/NaturalFamily/README.zh.md) |
| 零转数迁移例子 | [自由流](Migration/KernelReplay/README.zh.md) · [正长度惩罚](PenalizedMigration/KernelReplay/README.zh.md) · [核对记录](Migration/KernelReplay/verification.json) |
| 初值邻域与缩放 | [中文导读](PenalizedMigration/Research/OpenMigration/README.zh.md) · [英文证明](PenalizedMigration/Research/OpenMigration/MigrationOpen.tex) · [自由流](Migration/KernelReplay/Free.lean) · [带长度惩罚的流](PenalizedMigration/KernelReplay/Penalized.lean) |
| 给定时间内的位移上界 | [中文导读](Migration/Research/Stress/README.zh.md) · [八页英文短文](Migration/Research/Stress/Stress.tex) · [Lean 证明](Migration/Migration/Stress/Displacement.lean) |
| 变系数配平方 | [迁移估计的解析简化](Migration/Research/AdaptiveRate/README.zh.md) |
| 曲率加权中心与共同圆盘 | [原稿与两档范围](Migration/Research/TurnCenter/README.zh.md) · [实际曲线上的证明](Migration/TurnCenter/README.zh.md) |
| 正应力相位与凸包 | [严格包含的条件](Migration/PhaseHulls/Research/StrictHulls/README.zh.md) · [全程共同圆盘与显式半径](Migration/PhaseHulls/Research/CommonDisk/README.zh.md) · [独立 Lean 工程](Migration/PhaseHulls/README.zh.md) |

<details>
<summary>补充资料与早期证明（38 项）</summary>

- [全时解](Migration/KernelReplay/Chain.lean)
- [分析证明](Migration/Research/UnforcedFlow/Continuation/Assembly.zh.md)
- [解析传递](PenalizedMigration/Research/ParameterTransfer.zh.md)
- [解析部分的公理检查](PenalizedMigration/Research/ParameterVerification.json)
- [统一比较](PenalizedMigration/Research/AngleEnergy/PenaltyTransfer.md)
- [初值与验证](PenalizedMigration/Research/ExplicitPenalty/README.md)
- [惩罚项的能量估计](PenalizedMigration/Research/ExplicitPenalty/JacobiPenalty.md)
- [迁移证明](Migration/Research/UnforcedFlow/CertifiedMigration.md)
- [独立复算与两端位置](Migration/Research/UnforcedFlow/IndependentInteger/README.md)
- [舍入误差的 Lean 证明](Migration/Research/UnforcedFlow/RiccatiForm/RoundingProof.md)
- [真实曲线的误差累计](Migration/Research/UnforcedFlow/ClockJacobiTransport.md)
- [各时间段的接续证明](Migration/Research/UnforcedFlow/RestartComparison.md)
- [连续 27 段的输入核验](Migration/Research/UnforcedFlow/RiccatiForm/Source200to223.md)
- [最后一段的完整谱估计](Migration/Research/UnforcedFlow/RiccatiForm/RawMatrix226.md)
- [新增 24 段的原始系数核验](Migration/Research/UnforcedFlow/RiccatiForm/Source176to199.md)
- [51 段的周期积分与剩余条件](Migration/Research/UnforcedFlow/RiccatiForm/ZeroSpectrum.md)
- [连续 57 段的输入及 7 段的矩阵交叉项](Migration/Research/UnforcedFlow/RiccatiForm/Source170to175.md)
- [从初始切线方向开始的局部演化](Migration/Research/UnforcedFlow/RestartDuhamel.md)
- [真实曲线的角度演化](Migration/Research/UnforcedFlow/ElasticAngleIdentification.md)
- [给定初始角度后的短时间唯一性](Migration/Migration/RestartGaugeEndpoint.lean)
- [连续 63 段的输入](Migration/Research/UnforcedFlow/RiccatiForm/Source164to169.md)
- [最后七段的完整矩阵与六个物理半段的估计](Migration/Research/UnforcedFlow/RiccatiForm/RescaledSuffix.md)
- [从实际曲线到傅里叶方程](Migration/Research/UnforcedFlow/ActualAngularEvolution.md)
- [18 段原始矩阵核验](Migration/Research/UnforcedFlow/RiccatiForm/PhysicalSegment209to226.md)
- [具体初值与角度](Migration/Research/UnforcedFlow/ReferenceLaunch.md)
- [500 项初值的闭合误差](Migration/Research/UnforcedFlow/ExactInitialClosure.md)
- [全时间区间的曲线唯一性](Migration/Research/UnforcedFlow/PhysicalReconstruction.md)
- [第 178 至 226 段核验](Migration/Research/UnforcedFlow/RiccatiForm/PhysicalSegment178to226.md)
- [初始整条曲线的高度](Migration/Research/UnforcedFlow/InitialSupport/InitialSupport.md)
- [无条件的初始高度定理](Migration/Migration/SupportCertified.lean)
- [实际曲线的局部存在性](Migration/Research/UnforcedFlow/NativeLocalExistence.md)
- [首段实际误差与后段积分估计](Migration/Research/UnforcedFlow/RiccatiForm/PhysicalSegment176to226.md)
- [首时刻加权误差](Migration/Research/UnforcedFlow/RiccatiForm/FirstLaunch.md)
- [分段解的拼接](Migration/Research/UnforcedFlow/QuarterValidation.md)
- [从实际初值出发的误差界](Migration/Research/UnforcedFlow/ReferenceJetWindow.md)
- [从角度解重建平面曲线](Migration/Research/UnforcedFlow/AngularPhysicalEvolution.md)
- [初始时间段内的任意阶空间正则性](Migration/Research/UnforcedFlow/AllSpatialOrders.md)
- [逐点恢复原始参数下的弹性流](Migration/Research/UnforcedFlow/OriginalLabelMotion.md)

</details>

## 简单闭曲线迁移的辅助定理

| 主题 | 资料 |
| --- | --- |
| 平稳波与雅可比算子 | [构造](Migration/Research/StationaryWave/README.zh.md) · [谱隙](Migration/Research/BlochGap/README.zh.md) · [负特征函数](Migration/Research/GroundMode/README.zh.md) · [12 组证明和核验记录](Migration/Research/Simple/WaveChecks.zh.md) |
| 角宽、能量和拉直 | [屏障](Migration/Research/EnergyBarrier/README.zh.md) · [耗散常数](Migration/Research/Straightening/README.zh.md) · [给定全时流的拉直](Migration/Research/GraphLinearization/README.zh.md) |
| 第 13 节的无自交判据 | [统一弦长下界](Migration/Research/PhaseEmbedding/README.zh.md) · [Lean 定理](Migration/Migration/Carrier/StableEmbedding.lean) |
| 初始嵌入与指定转数 | [自由流与整段系数的等价性](PenalizedMigration/Research/FreeToPenalty/README.zh.md) · [切线转数](Migration/Research/Turning/README.zh.md) · [自由流指定长度](Migration/Research/SignedCover/README.zh.md) · [惩罚流的长度范围](PenalizedMigration/Research/PenalizedDegree/README.zh.md) |
| 三阶位移与高度分配 | [中文导读](Migration/Research/Simple/README.zh.md) · [解析研究稿](Migration/Research/Simple/Simple.tex) · [Lean 定理](Migration/Migration/Drift/Theorem.lean) · [长度惩罚问题](PenalizedMigration/Research/Simple/README.zh.md) |
| 折返点与对数损失 | [中文导读](Migration/Research/Density/README.zh.md) · [英文证明](Migration/Research/Density/Density.tex) · [Lean 主定理](Migration/Migration/Density/Theorem.lean) |
| 薄椭圆的法向模式 | [中文导读](Migration/Research/Focus/README.zh.md) · [解析证明](Migration/Research/Focus/Focus.tex) · [平面模式分类](Migration/Migration/Focus/Theorem.lean) |
| 线性方程与切向分解 | [中文导读](Migration/Research/Phase/README.zh.md) · [英文证明](Migration/Research/Phase/Phase.tex) · [上下界](Migration/Migration/WaveEdgeSharp.lean) · [切向分解](Migration/Migration/WaveFinal.lean) · [两处转弯的方程与平移剖面的完整端值判据](Migration/Research/MovingChart/README.zh.md) |

## 相关问题

另外，仓库验证了非闭曲线中存在非直线的完整平移解。[开放曲线平移解](OpenTranslators/)

## 历史记录

早期资料保留了当时的假设、计算规模和检查结果。查看现行定理时请以[核验范围](Verification.zh.md)为准。

- [整理前的首页](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/f2bbeacfe70dd2f327fa823d1109f16bfd2307b0/OpenProblems/README.md)
- [历次核验记录](STATUS.txt)
- [原论文与相关文献](Results.zh.md#文献范围)
