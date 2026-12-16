# 从离散的角度数据到真实曲线越线

设 $s$ 为剩余的归一化时间。每段的起点是 $s=S$，终点是 $s=0$。因此按物理演化的顺序，网格编号从 453 降到 0。

## 证明的三个关键点

1. **真实初值只有一个待定数。** 选 27 个正奇频率，再用一个正弦项调节。半周对称把闭合条件化成一个实方程。[初值定理](../../../Migration/SeedFinal.lean)保证唯一闭合参数、全时演化和初始高度下界。[参数估计](../../../Migration/FineFinal.lean)把真实角度与可写成二进制分数的角度之差控制到 $2^{-210}$。只需在第一个时间段插入这一修正，并让它在该段末端消失。
2. **每段独立核验。** [整数检验](../../../Migration/BudgetTestFinal.lean)控制角度、半径与高度。[单段定理](../../../Migration/AssemblyEdge.lean)用同一条边界记录连接相邻两段。记录中只有端点角度的全部傅里叶系数、半径和高度。[拼接定理](../../../Migration/AssemblyChain.lean)允许按任意次序合并相邻的已核验区间。
3. **末态只要接近六频率模型。** 在末态角度中减去六个确定模式，对全部剩余系数作[平方和检验](../../../Migration/AssemblyTarget.lean)，就能验证均方根不超过 $1/800$。这里比较的是整个圆周上的函数。[两端条件](../../../Migration/AssemblyEnds.lean)同时检验真实初值和终点标量不等式。

## 结论与核验范围

[总定理](../../../Migration/AssemblyFinal.lean)给出了从一条完整的 454 段证明链和两个端点条件到真实解的推论。同一条全时解一开始所有点的高度都至少为 $1/100$，某个正时刻所有点的高度都严格小于 $-1/1000$。参数沿曲线可以有切向速度。通用定理的公理检查独立于给定 454 段的数据检验。

两个端点已通过 Lean 内核求值，454 段数据和全部拼接已核验。[具体例子和复算说明](../../../Native/README.zh.md)列出了最终定理依赖的 908 次原生判定，以及与只使用标准公理的通用拼接定理之间的关系。

## 相关推导和既有方案

[单段完整条件](BudgetTest.zh.md) · [端点检验](TestCaps.zh.md) · [正频率与能量](RowEnergy.zh.md) · [半径和高度的多项式检验](TimeCalc.zh.md) · [导数递推](FastRate.zh.md) · [分频求和](FastTime.zh.md) · [单点数据](TimeData.zh.md) · [大整数计算的三个恒等式](CompactTest.zh.md) · [同时控制误差和导数](BandTest.zh.md) · [旋转方程简化高度检验](SpinTest.zh.md) · [还原每一段的几何条件](ArcPath.zh.md) · [整数检验程序的正确性](PackedTest.zh.md) · [角方程的四项检验](ProductTest.zh.md) · [时空多项式](Bigraded.zh.md) · [模平方与导数界](SpectralCap.zh.md) · [闭合参数的高精度区间](Fine.zh.md) · [低次乘法检验](Ribbon.zh.md) · [整数网格和误差限额](Grid.zh.md) · [单点速度和高度](Point.zh.md) · [单一转角残差与闭合](Discount.zh.md) · [六频率终点区域](Target.zh.md) · [27 项初值与全时解](Seed.zh.md) · [转角的直接标量判据](Direct.zh.md) · [闭合校正与时间窗](Gauge.zh.md) · [三次估计与能量表的消去](Cubic.zh.md) · [从变分到严格分离](Slope.zh.md) · [变分的中点估计](Half.zh.md) · [短时间窗与二阶导数](Mild.zh.md) · [圆周热核与统一判据](Kernel.zh.md) · [首次接触与曲率比较](Clockwork.zh.md) · [从转角误差控制法向速度](Flux.zh.md) · [全区间的标量估计](Local.zh.md) · [从转角重建曲线](Scalar.zh.md) · [终端形状的无网格证明](Factor.zh.md) · [闭合曲线与分段预算](Label.zh.md) · [二阶矩阵判据](Square.zh.md) · [从残差到高度](Response.zh.md) · [光滑依赖与最高点比较](Variation.zh.md) · [两条真解的比较](Comparison.zh.md) · [全时延拓](README.zh.md) · [单一残差估计](../../../Research/UnforcedFlow/Elementary/README.zh.md) · [首段物理解](../../../Research/UnforcedFlow/QuarterFirstPhysical.md) · [高频下的共同圆盘](../../../Research/PhaseHulls/StrictPhaseHulls.md) · [一圈时的不迁移条件](../../../Research/TurnCenter/TurnCenterProjection.md) · [多重绕行的不迁移条件](../../../Research/TurnCenter/TurnWidthDisk.md) · [四个子区间的误差定理](../../../Migration/VerifiedLaunch.lean) · [第三项平方和](../../../Research/UnforcedFlow/ThirdVerified.md) · [第二项平方和](../../../Research/UnforcedFlow/SecondVerified.md) · [第一项平方和](../../../Research/UnforcedFlow/FirstVerified.md) · [生成四组数据](../../../Research/UnforcedFlow/QuarterWordEnergies.md) · [首段的内核验证](../../../Research/UnforcedFlow/QuarterKernelMoments.md) · [三个平方和](../../../Research/UnforcedFlow/QuarterQuadratic.md) · [首段稳定性与一次平方](../../../Research/UnforcedFlow/QuarterMomentsActual.md) · [首段整数复算](../../../Research/UnforcedFlow/QuarterIntegerResidual.md) · [实际多项式残差](../../../Research/UnforcedFlow/QuarterPhysicalResidual.md) · [首时刻加权误差](../../../Research/UnforcedFlow/RiccatiForm/FirstLaunch.md) · [分段解的拼接](../../../Research/UnforcedFlow/QuarterValidation.md) · [独立复算](../../../Research/UnforcedFlow/IndependentInteger/README.md)
