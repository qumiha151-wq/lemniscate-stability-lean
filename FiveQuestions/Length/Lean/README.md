# 转角与耗散

[正文](../Angular.zh.md) · [Lean 源码](AngularBarrier.lean) · [公理输出](verification.json)

模块用 Lean 4.33.1 和固定 mathlib 缓存直接编译。AngularBarrier 中的七个定理只用标准公理。在有相应依赖的环境中也可以在本目录运行 `lake build`。

- `sign_identity`、`good_sign` 和 `other_sign` 验证端点斜率取不同符号时的二次式估计。
- `polynomial` 用两个有理系数恒等式证明，正文第 2 节的八次多项式在整个 $[1/2,\infty)$ 上为正。
- `height`、`block` 和 `absorb` 把任意有限块的振荡估计与势能下界转化为高度控制，再分出 $b^{3/2}$ 项。

起点是实数和有限集。曲线微分、弧段积分、微分方程的定量连续依赖和图的构造仍由正文证明。

## 过零时的应力

[应力判据](../Stress.zh.md)的[第二个模块](StressCap.lean)有七个定理。`small_height`、`speed`、`crossing` 从局部应力上界导出点态下界。`payment`、`join` 用精确有理数支付两端的斜率项。`count` 和 `product_rate` 给出计数与下降估计的代数部分。每条声明的公理依赖见同一核验记录。

## 高频相位

[第三个模块](ZeroPhase.lean)新增九个定理，编译与公理输出在上面的核验记录中。

- [允许应力为零的相位证明](../ZeroStress.zh.md)用到的径向与角向抵消、乘子截断后的符号，分别见 `radial`、`angular`、`capped_branch`。
- [压缩引理](../Compression.zh.md)中接触集合与开区间的导数费用见 `contact`、`tent`。
- [只用长度上界的证明](../HighFrequency.zh.md)中，`saturation` 比较三个变分项，`bending_decay` 从积分不等式推出弯曲能界。`peak_alternative` 说明截断误差不消失会迫使出现最大量级的尖峰。`time_pair` 控制时间导数中的乘积项。

这个模块核验上述实数不等式。测度的紧性、沿路径运输、振子平均与方向测试的空间估计仍为解析证明。

## 从初始长度估计能量下降

[第四个模块](Bending.lean)有九条定理。它使用 Lean 的 module 格式直接编译。

- `initial_record` 对应[改进的多尺度初值估计](../Torus.zh.md)。`tangent_energy`、`profile_cost`、`change_space` 核验[一维常数](../Bending.zh.md)中切线比较、等号代价和换元的标量步骤。
- `loss` 代入相位上界，`clock_bound` 则在绝对连续函数上从几乎处处的不等式证明连续时间比较，允许物理时间停滞。输入包括正弯曲能及其负四次幂的绝对连续性。
- `relative_time`、`half_time`、`half_margin` 将能量比较换回相对时间。最后一条允许 1/2000 的绝对误差。振子平均常数的有理界由[整数程序](../oscillator.py)单独检查。

一维变分问题的存在性、正极小点的排除、极限应力的提取和由子列极限得到对所有初值的一致性仍由正文证明。

## 有效曲线的转向和椭圆刚性

[Turning](Turning.lean) 有四条定理。[转向证明](../Regularity.zh.md)第 5 节中，写 $A=\int\psi^2$，取任意 $s$，则 $A'R\ge 2c A/\mathcal P\ge 2c A(s)/\mathcal P$。在每个合适的倍增时间段，令 $B=2c A(s)/\mathcal P$。`slab` 通过实积分证明 $A(2T)-A(T)\ge B/C$，提供了不用指数函数的版本。若有一个固定非负检验函数给出严格负的积分，分部积分给出的 $A(s)$ 有统一正下界，这与 `no_reversal` 矛盾。不同末端的对照解可以不同。`density` 核对角度坐标的一个消去步骤。

[Heat](Heat.lean) 有十条定理。[平方和演化](../Heat.zh.md)中的 `density_rate`、`oscillator` 在实内积空间上用时间和空间导数证明相位密度变化及热方程。输入包含归一化速度方程和移动空间导数的交换关系。`at_left_max`、`space_second`、`heat_bound` 从导数定义、实函数单调性与紧致性证明非严格最大值比较，允许每一切片用不同的参数计算二阶导数。其余定理给出静止、两端相同、投影优化、周期误差与下降量的比较。

弱解的正则性、强最大值原理、标量热方程的存在和内部估计、椭圆轨道的紧性与傅里叶投影仍为解析证明。

## 最远点与两端估计

[Radius](Radius.lean) 的八条定理对应[半径判据](../Radius.zh.md)和[两端估计](../TwoEnds.zh.md)。

- `farthest` 和 `critical_integral` 从距离比较得到应力的线性上界，再用微积分基本定理核验三次矩的对数下界。
- `log_gradient` 和 `passage` 核对对数耗散式的配方与间隙内的系数下界。`crossing`、`bad_intervals` 控制穿越代价和异常时刻的总长度。
- `close_both` 合并从两端积分的不等式。`displacement` 控制与段长无关的几何级数。

这里假定所用切片估计或微分不等式已经成立。短时间边值问题、带截断的相对误差估计、时间段的紧性和椭圆的极限识别在正文证明。

## 直径与相位质量

[Diameter](Diameter.lean) 的七条定理核对[直径分类](../Diameter.zh.md)的以下步骤。

- `contact` 从改变年龄后的比较得到同时满足应力下界和平方和下界的点。
- `production`、`absorb`、`propagate` 分别核对加权对数的局部恒等式、混合项的吸收和振幅比较。
- `phase_mass` 与 `profile` 核验半个振子周期的相位积分与半圆形密度。 `length_bound` 合并投影和相位积分给出的两个长度下界，确定等号的必要条件。

取极限、分支的选择及从空间积分到全时间的论证仍见正文。


## 零应力与直径比较

[OrderedSamples](OrderedSamples.lean) 的六条定理针对[取样稿第 2 节](../OrderedSamples.zh.md)。输入是每张有序表切开时的误差界与允许跳过插入点的单调性。取 $N=k+1$，`insertion` 证明对 $n=N,\ldots,2N$ 的插入差求和至少为 $-2NC_0$，适用于任意列表大小和任意插入位置。它使用两侧得分的精确消去及有限求和。

[DiameterMass](DiameterMass.lean) 的七条定理核对[应力的截断符号](../WeakPeak.zh.md)、平方根的耗散、[最弱一端的角度和径向常数](../DiameterMass.zh.md)以及直径的总积分。`radial_angular` 的输入中保留了负矩上界与分部积分后的径向亏损上界。

[FreePeak](FreePeak.lean) 的五条定理核对[原曲线上的估计](../FreePeak.zh.md)。前两项能量上界的负四次幂斜率、短弧的八次幂估计与尖峰小弧的下界都按实数验证。`slab` 和 `tail` 用实积分将有限时间段和尾部所需的点态上界转成积分上界。

取样极值、双尺度误差、无总变差界的图测度论证、重排的弱比较和尖峰排除中的紧性步骤仍为书面证明。

## 空间位移和直线两侧的往返

- [Travel](Travel.lean) 的八个定理核对[半平面估计](../Travel.zh.md)中切向的恢复、应力和局部能量的导数、截断通量、两种弧长下界、消去初始能量的无穷递推、逐层减半和最后一段弧的判别。
- [Crossings](Crossings.lean) 的七个定理核对[投影比较](../Crossings.zh.md)。给每个标记附一个自然数，代表所在的连通分支。只要相邻标记不同且没有交叉穿插，就能对任意长度的表给出所需的分支数下界。其余定理核对循环间隙的求和、分支费用、直线高度积分及宽度选择。

从自由弹性流得到截断积分不等式、从参数圆柱的拓扑得到不交叉条件和由面积公式恢复实际长度，仍见论文。

## 应力与位置的联合比较

[Pressure](Pressure.lean) 的十条定理对应[应力比较](../Pressure.zh.md)与[空洞估计](../Reach.zh.md)。`production`、`divergence` 核对空间导数展开与分部积分后的局部代数。`spatial_square`、`supersolution`、`absorb` 合并速度和损失，控制混合项。`clip_equation` 由一阶微分方程证明截断函数的二阶恒等式，`clip_supersolution` 处理截断后的比较符号。最后三项核验二次函数及从全部正二次比较式得出距离与应力的联合上界。

时变取样测试、过零极限、空球估计的局部积分及由测度收敛回到全曲线的论证见正文。

## 一般流中的椭圆和直径

[Oscillator](Oscillator.lean) 的六条定理用于[一般流的简谐运动极限](../Oscillator.zh.md)。`weighted_flux` 和 `weighted_absorption` 核对加权热不等式中的通量及对数测试的符号。`tilt` 和 `contact` 计算两种年龄比较产生的应力下界。`flat_window` 从总下降量中选出下降较少的一段。`harmonic` 由实际的一阶导数方程在任意包含零的凸区间上证明每个坐标的简谐公式。

相位换元、弱极限、对数估计的积分和几何极限的选取仍见书面证明。

## 同一应力积分中的运动、拐点和长度

- [WeightedTravel](WeightedTravel.lean) 的六个定理对应[带权穿越估计](../WeightedTravel.zh.md)。前三项以应力的四次根为变量，核对短段与两种长段的幂次，特别是 $E^2BG$ 对 $H^{15/4}$ 的控制。后三项处理 $29/30$ 次幂的吸收、系数 $2^{-91}$ 的迭代及从能量估计得到全长上界的最后一步。
- [Charge](Charge.lean) 的十二个定理对应[应力积分](../Charge.zh.md)和[自相似求和公式](../ChargeProfiles.zh.md)。前五项由应力导数、密度的偏导关系和纯法向输运式推导出含 $Q$ 的局部平衡。第六项核对含 $F_s$ 的平方配方，之后四项证明在 $-R^2/16\le kF\le 2R^2$ 时保留带权耗散的 $5/16$。最后两项核对端点项系数与时间上确界的估计。

沿曲线的局部积分、临界尺度的选取、曲率零点附近的极限、原对数增长例子的带权极限仍为书面证明。Lean 验证中用到的密度偏导关系来自正文 (5)，没有把这些输入包装成一般对数上界。

## 最佳大应力权和终时检验

- [Average](Average.lean) 的十一条定理核对[临界权重的证明](../Average.zh.md)中的双重周期平均值及其零导数、归一化后的系数抵消、不同尺度的分离和计数、核的空间通量、线性边界的平方吸收与对数界、最后的全长估计。
- [Terminal](Terminal.lean) 的九条定理核对[终时检验](../Terminal.zh.md)中的尺度原函数导数、积分密度、误差控制、带符号上界、时间加倍的归纳、振子常数和对数系数，以及最佳性论证中的标量推论。

周期函数的二阶原函数去掉二次和一次项后，用周期部分的中心二阶差商表示双重平均。Lean 从这一表达式出发。识别自由弹性线、积分核的变化、极大函数不等式的应用、连续几何估计和自相似解的选取仍由正文证明。

## 曲率零点和单位圆上的两个方向

- [Defect](Defect.lean) 的七条定理核验[零点等价定理](../Defect.zh.md)中的材料两端点微分、伸缩系数的定积分抵消、应力恒等式、吸收、单位时间段的积分比较及离散迭代。
- [CircleLaw](CircleLaw.lean) 的十条定理核验[圆周极限](../CircleLaw.zh.md)中的平方曲率方程和谱隙、材料集合测度估计的末步、圆心变化式、沿固定符号弧积分及有限循环求和、共同角速度的抵消、两份剖面的系数和计数误差。

窗口估计、统一解析半径、零点紧性、变长圆上的热核估计、极限分布与实际剖面的匹配仍由书面证明给出。
