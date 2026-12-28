# 高应力相位极限下的共同圆盘

[自由流的迁移问题](../../README.md) · [严格包含原稿](../Research/PhaseHulls/StrictPhaseHulls.md) · [半径原稿](../Research/PhaseHulls/ExplicitPhaseRadius.md) · [验收范围](../../Completion.zh.md)

这个子项目用于自由迁移问题的 M1、M2。通过相对路径引用 [Migration](../lakefile.lean) 和 [LengthGrowth](../../LengthGrowth/lakefile.lean)。在本目录运行 `lake build`。

## 两条主定理

- [共同圆盘及原稿的显式半径](Research/CommonDisk/README.zh.md)由 `Radius.common_disk` 给出。圆心对整个闭时间段相同。
- [严格包含](Research/StrictHulls/README.zh.md)由 `Disk.strict_hulls` 给出。较早时刻与零分离时只需时间间隔条件，允许该时刻取零时给出两种初始力条件。

## 证明顺序

| 证明步骤 | Lean 核验内容 |
| --- | --- |
| [一维投影的时间求导](Research/ProjectionTests/README.zh.md) | 在正则切片的满测集上解释积分检验的弱导数。 |
| [投影的弱比较](Research/WeakComparison/README.zh.md) | 在两个正则时刻之间传递支撑上界。 |
| [投影的严格比较](Research/StrictComparison/README.zh.md) | 排除支撑值在正则时刻之间保持不变。 |
| [物理时间下的支撑函数](Research/PhysicalSupport/README.zh.md) | 由实际相位轨迹推出正则时刻之间各方向支撑函数严格递增。 |
| [初末相位迹](Research/PhaseTraces/README.zh.md) | 将正则切片的严格包含延拓到主时段的两个端点。 |
| [停钟时段的空间估计](Research/BranchIntegral/README.zh.md) | 在原曲线上比较分支积分和弯曲能量，保留含实际力的误差。 |
| [停钟时段的时间估计](Research/BranchVariation/README.zh.md) | 直接对光滑曲线的两个加权积分求导并消去力的空间导数。 |
| [短时间估计与支撑值检验](Research/SupportTests/README.zh.md) | 将两个加权积分的变化量限制在物理时间差和耗散给出的范围内，并证明能量检验的极限能识别支撑值。 |
| [停钟区间和全时钟比较](Research/StoppedSupport/README.zh.md) | 证明初端单向包含、小初始力下的等号和末端等号，得到跨越停钟区间的共同支撑下界及严格比较。 |
| [返回原曲线](Research/HullPassage/README.zh.md) | 在原坐标中定义闭凸包、共同圆盘和严格包含，证明全方向一致收敛以及两种结论从极限传回子列的步骤。 |
| [实际流的严格包含](Research/StrictHulls/README.zh.md) | 证明原稿（3）和允许第一时刻取零的版本，保留两种初始力条件。 |
| [从投影宽度到共同圆盘](Research/PhaseWidth/README.zh.md) | 用直径和第三个点的重心取得六分之一宽度的圆盘，并核对初端相位的转向估计怎样给出原半径中的因子 12。 |
| [半径公式的原始参数](Research/AngularData/README.zh.md) | 保留未缩小的应力和长度下界，核实相位周期范围、正则切片上的系数范围和中间三分之一内的角度能量估计。 |
| [角度比较的隐式时间步](Research/AngularStep/README.zh.md) | 在连续的空间系数下解周期通量方程，保持角度增量，证明每步的能量估计。 |
| [角度总变差](Research/AngularVariation/README.zh.md) | 在导数可以为零的情况下，给出一步加权总变差估计，同时保留非周期检验的端点项。 |
| [周期高斯检验](Research/GaussianPairing/README.zh.md) | 向后一步的余项、有限和的端点极限与加权变差的传递。 |
| [显式半径与初始角度](Research/RadiusConstants/README.zh.md) | 从实际切向构造角度，按原稿的常数控制隐式比较步骤。 |
| [比较角的局部平均](Research/AngleGuide/README.zh.md) | 用一个随时间变化的参考角替代局部角度的分片，控制其导数和时间增量。 |
| [角度误差的耗散估计](Research/RelativeIntegral/README.zh.md) | 核对相对误差恒等式，控制系数差和半径导数产生的误差。 |
| [实际曲线的相对误差](Research/RelativeTrace/README.zh.md) | 从物理时间弱方程验证固定检验的链式法则与逐时比较。 |
| [时间步的误差合并](Research/ComparisonClock/README.zh.md) | 由物理切向的时间连续性控制角度跳跃误差，再以积分因子累积。 |
| [实际方向的角度逼近](Research/AngularApproximation/README.zh.md) | 从已有环带和能量控制出发，使早期实际方向与比较角的加权误差任意小。 |
| [共同圆盘定理](Research/CommonDisk/README.zh.md) | 在实际曲线上证明所有时刻共享一个半径为 $\rho K$ 的闭圆盘，并给出原稿的 $\rho$。 |
