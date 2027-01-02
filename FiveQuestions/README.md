# 自由弹性流的五个后续问题

这里收录[原项目](../OpenProblems/README.md)之后的研究稿、区间核验程序和部分 Lean 定理。各篇可以分别复核。前四项讨论平面闭合自相似浸入，允许旋转和自交。最后一项讨论随时间变化的自由弹性流。

写 $L$ 为长度，$k$ 为有向曲率，$U=L\int k^2\,ds$。以 $N$ 表示转数绝对值，$2M$ 表示拐点数。计能级时包含重复遍历，计图形时采用原始遍历。相似中心取原点，膨胀率归一为 $1$ 时，旋转率写作 $b$，应力向量为 $S=(k^2/2)T+k_sN$，$A^2=\max |S|$。

## 从双扭线到高能图形

[单周期能谱与图形计数](Bands/README.zh.md)把能量和闭合分开。设最短支撑周期的转角绝对值是 $2\pi p/q$，分数已约分。原始遍历中 $e=U/q^2$。对全部 $e\le160$ 的非圆解，旋转率都为零，每段有两个简单拐点。这个范围允许总能量任意大。

- $0<p/q<\alpha_*$ 时恰有两张，$\alpha_*\in(0.234315137,0.234315142)$。同一转数固定而分母增大时，能量分别为 $16\pi q^2+O(1)$ 和 $36\pi q^2+O(1)$。按最大半径归一后，一张趋于圆周，一张趋于闭圆盘。
- 还有一段从约 $0.602349$ 到 $0.661454$ 的转角，每个有理数对应一张。最低单周期能量在 $156.88227$ 与 $156.88229$ 之间。完整端点、零转数和计数公式见[定理 1 至 3](Bands/README.zh.md)。
- 本范围内的非圆嵌入图形恰是 $p=1,\ q\ge6$ 的较低能量一张。不存在完全位于本范围内的非平凡连续族。此前的[无镜面构造](Mirror/Unbounded.zh.md)需要更高的单周期能量。

[逐个转角的整数判定](Bands/Count.zh.md)已覆盖 $q\le708888708784840030693414$。在同一能量范围内，$q\le10^9$ 的原始非圆图形共有 160,412,448,248,993,754 张。这个数字无需逐张求解微分方程。分支的三处边界在全部分母间共用。

## 同转数圆上方有多少图形

[同向圆端](Circular/README.zh.md)把静态分类和长度研究放在同一个单位中。以 $d_*=\sqrt U-2\pi N$ 衡量能量差。对任意非圆解，曲率零点总重数至多为 $C d_*$。转数 $N$ 充分大时，同转数非圆解的最低能量比 $4\pi^2N^2$ 高出一次量级。在 $d_*$ 有界的极限，全部多出的首阶能量分解成有限条[同向开弧](Circular/Compact.zh.md)的贡献。它们与产生对数增长的反向开弧有不同的作用。

[不限制旋转率的分类](Circular/Rotation.zh.md)确定了充分大转数 $N$ 下最低三个能级。除 $N$ 重圆外，$U\le (2\pi N)^2+20\cdot2\pi N$ 的闭合解恰为两张。它们无旋转、镜面对称、各有两个简单拐点。去掉能量条件，改为只有两个曲率变号点，得到完全相同的两张。其能量分别为 $4\pi^2 N^2+2\pi N D_i-h_i(h_i+D_i)+O(e^{-\delta N})$，其中 $D_A\in(17.2190,17.2191)$，$D_B\in(19.4832,19.4834)$。对充分小的旋转率，[能量差上限可以放宽到 $30\cdot2\pi N$](Circular/Exhaustion.zh.md)。

在足够小的固定位置误差下，转数 $N$ 且 $d_*\le D$ 的可区分原始图形数的对数与 $D\log(2+N/D)$ 同阶，其中 $D_0\le D\le N$。[上界](Circular/Excess.zh.md)对所有解成立。[下界](Circular/Codes.zh.md)只需旋转率非零、逐张孤立的图形。两条已核验开弧任意排列、固定段数，允许旋转时，只要第二长间距和最短间距之比不超过[任意预先给定的常数](Circular/Cones.zh.md)，各间距充分长，就得到包括退化根的孤立性与计数首项。最长间距可以单独任意长。更一般地，[第二长间距可以达到指数大小](Circular/LogGap.zh.md)。只要最短间距至少为 $\alpha^{-1}\log(2+\Theta)+K_m$，就得到不受比例限制的完整计数首项，其中 $\alpha$ 是圆附近的指数衰减率。在这个范围之外，[递归切割定理](Circular/TwoCuts.zh.md)允许第二长间距任意大，条件是它比第三长间距大一个充分大的固定倍数，且切出的两段各自满足文中的开链规则。两条开链都允许有重根。[两段](Circular/Two.zh.md)、[三至四段](Circular/Four.zh.md)和[五段](Circular/Five.zh.md)只要求各间距充分长。

圆附近有一个[解析第一积分](Circular/Normal.zh.md)。[无旋转时的孤立性](Circular/Twist.zh.md)适用于任意固定次数的两种开弧连接，允许任意间距比。其核心是伸缩频率、振荡频率和切向转角对第一积分有不同的响应，[三个行列式](Circular/twist.py)均严格离开零。穿过同向开弧时，第一积分的一个实读数发生三阶变化。这给出[间距和旋转的判据](Circular/Spacing.zh.md)。在两种已核验开弧的拼接邻域内，一次支撑转过 $\Theta$，令 $h=\pi/\beta$。三次离圆时原始图形张数为 $(\Theta/h)^2/3+O(\Theta)$，四次为 $(\Theta/h)^3/18+O(\Theta^2)$，五次为 $463(\Theta/h)^4/71280+O(\Theta^3)$。三种情况都排除非平凡连续族，几乎全部图形的旋转率非零。对极长的间距，[两端频率差](Circular/Detuning.zh.md)和[短链的旋转率](Circular/Residues.zh.md)分别控制局部孤立性和哪些开弧能接起来。

## 从换向次数同时看图形与长度

取膨胀率 $1/2$，把曲率达到 $1/2$ 和 $-1/2$ 的相邻记录按同号分组。闭合自相似解在[固定距离内的两次换向](Length/Passage.zh.md)和全部曲率零点数 $Z$ 具有同一量级。[曲率与位置的统一估计](Circular/Moments.zh.md)给出
$$
 Z\asymp \int\big||k|-1\big|\,ds\asymp\int\big||X|-1\big|\,ds,\qquad
 \frac{U-L^2}{L}\asymp\sum_{k(z)=0}\sqrt{1+|S(z)|+|X(z)|^2}.
$$
不给定转数，只要求 $\sqrt U\le B,\ Z\le M$。按弧长同步比较，在固定的小位置误差下，[可分辨图形数](Circular/Resolution.zh.md)的对数与 $M\log(2+B/M)$ 同阶，$M_0\le M\le B$。只看点集时，去掉能量限制仍有 $O_\rho(M^{2/3})$ 的对数上界。

[正反圆端的分类](Circular/Switches.zh.md)给出长度增长与闭合图形之间的一个差别。只发生一次大幅换向的定形开曲线唯一，它使归一化长度减少。恰有三次换向且增长的定形剖面也唯一，就是原有对数增长构造使用的那条。闭合自相似解必须在同一旋转率下配对，每对异向极限至少需要八次换向。因此一圈至多六次换向时，$\sqrt U-2\pi N$ 有绝对上界。

**对实际流，最低次数恰为六。** [长度定理](Length/Six.zh.md)用同样的两个高度 $\pm1/2$，允许小幅反复过零和过渡形状随时间变化。晚期每圈至多四次大幅换向时，$L=O(t^{1/4})$。每个整数转数都有六次换向并达到 $t^{1/4}\log t$ 的例子。证明把[多尺度的角度差](Length/Scales.zh.md)与[带位置的通量](Length/FluxCheck.zh.md)结合，给出适用于任意闭合流的积分估计。只有一圈至少六次换向时，才需要累计短距离内的相邻换向。

## 研究结果

| 问题 | 目前得到的结论 | 复核入口 |
|---|---|---|
| 高能量图形如何枚举 | [大转数下仅两次变号](Circular/Rotation.zh.md)的非圆解恰有两张。固定转数和相对圆的能量差后，得到有限精度图形数的上下界。在 $U/q^2\le160$ 时得到按转角分类的精确张数。在相对应力有正下界的长周期范围中，按偏移整数列出全部闭合候选，$M\ge C N^{3/2}$ 时得到精确张数。对同一个固定的应力比下界，任意给定张数都能由无穷多组 $M,N$ 实现。一般情形给出普通根的无重复生成法、覆盖全部退化情形的解析参数表和逐级图形编码。峰值应力趋于无穷时，完成全部极限点集分类。弧长平均曲率平方趋于无穷时，给出能量与拐点数之比的全部极限。固定转数绝对值为 $m\ge1$ 时，能量不超过 $B$ 的原始图形至少有 $c_mB^{(m+1)/3}$ 张。按弧长比例行走，在任意充分小的固定位置误差下，可区分图形数的对数与能量上限的平方根同阶 | [同向圆端](Circular/README.zh.md) · [两段能谱](Bands/README.zh.md) · [偏移整数与张数](Mirror/LongReturns.zh.md) · [形状与弧长分布](Mirror/ShiftGeometry.zh.md) · [同组整数的张数](Mirror/Multiplicity.zh.md) · [二次范围的三图形定理](Mirror/Quadratic.zh.md) · [零至五张](Mirror/FiveShapes.zh.md) · [全部极限点集](Catalogue/Star.zh.md) · [能量比的全部极限](Catalogue/AllMoments.zh.md) · [直径的联合分布](Catalogue/DiameterLaw.zh.md) · [椭圆方向](Catalogue/Arcs.zh.md) · [位置分布](Catalogue/PositionLaw.zh.md) · [整张图的极限](Catalogue/Envelope.zh.md) · [能量与拐点](Catalogue/EnergyWindow.zh.md) · [逐项生成](Catalogue/Charts.zh.md) · [全部图形的编码](Catalogue/README.zh.md) · [固定转数计数](Cyclic/README.zh.md) · [十种排列的构造与计数](Words/README.zh.md) |
| 第三个不同的能级 | $U_3=16\pi^2$，只由二重圆达到。零转数有两种证明，新证明用三个低频和全体高频的整体估计，省去轨道积分 | [单周期分类证明](Bands/README.zh.md) · [傅里叶证明](ThirdLevel/Fourier.zh.md) · [独立的双向积分证明](ThirdLevel/README.zh.md) |
| 高应力是否迫使镜面对称 | 固定非零转数时有尖锐的临界幂次 $A^{2/3}$。应力比有固定正下界且单段转数满足 $\log(2+N/q)\le c_d A^2$ 时仍有镜面。转数不受限时，即使最小应力与最大应力之比趋于 $1$，仍有旋转率非零的原始解。在固定相对应力下，首次失去镜面所需的单段转数，其对数与峰值应力同阶。每个固定应力要求下，旋转率在零旁的一段区间稠密 | [反射失效的尺度](Mirror/Scale.zh.md) · [长周期的反射](Mirror/LongReturns.zh.md) · [对数估计](Mirror/LongHarmonic.zh.md) · [圆心附近的证明](Mirror/Cartesian.zh.md) · [圆端点的共振](Mirror/CircleEdge.zh.md) · [非零旋转率与闭合](Mirror/Rotating.zh.md) · [无界转数](Mirror/Unbounded.zh.md) · [固定非零转数](Cyclic/README.zh.md) · [零转数](Transition/README.zh.md) · [反射定理](Mirror/README.zh.md) |
| 是否存在真正的连续族 | 单周期能量至多 $160$ 时排除。在相对应力有正下界、峰值充分大且 $\log(2+N/q)\le c_d A^2$ 时也排除。固定总能量上限后，证明图形数随位置精度增长的幂次恰为自由参数维数。提出只凭点集判断孤立性的一般条件，并在高相对应力下构造指数多张分别孤立的图形。三图形定理的三张都不能沿连续族变形，其中两张却有任意近的其他闭合图形。全局存在性未定 | [五次离圆](Circular/Five.zh.md) · [三、四次离圆](Circular/Four.zh.md) · [多次离圆](Circular/AllOrders.zh.md) · [三张图形的孤立与累积](Tube/ThreeTypes.zh.md) · [长周期计数](Tube/Counts.zh.md) · [两个转角与维数](Mirror/DiskReturns.zh.md) · [非零旋转率下的孤立性](Mirror/Rotating.zh.md) · [高应力计数](Mirror/Abundance.zh.md) · [图形孤立与局部连续族](Tube/README.zh.md) · [从点云读取维数](Catalogue/Dimension.zh.md) · [两个解析分支](Mirror/README.zh.md) |
| $t^{1/4}\log t$ 是否为所有解的最优上界 | 每个转数均有六次换向且达到此阶的解，至多四次时可去掉对数。一般估计仅累计每圈至少六组时的短距离换向。若实际变号次数的 $13/9$ 次方在对数时间上长期平均有界，则成立。更弱的条件只看各段累计次数。若出现零应力点时内在偏差有界，则全部零点数有界，并有长度增长公式和圆周分布。无条件上界未决 | [六次分界](Length/Six.zh.md) · [半单位紧性](Length/Scales.zh.md) · [单次换向](Length/Passage.zh.md) · [时间平均](Length/TimeAverage.zh.md) · [指数核](Length/Exponential.zh.md) · [变号阈值](Length/Entries.zh.md) · [增长公式](Length/CircleLaw.zh.md) · [完整目录](Length/README.zh.md) · [达到此阶的解](../OpenProblems/LengthGrowth/README.md) |

## 如何阅读

**能级与图形。** [第三能级](ThirdLevel/README.zh.md)按完整遍历计能量。二重圆与一重圆在图形计数中是同一张图。若仅对原始曲线排列能级，不能把二重圆当作一张新图。

**有限精度和精确分类。** [逐项生成](Catalogue/Charts.zh.md)会在有限时间内列出任一指定的非退化图形。含退化根的完整参数表可逐项排除无效记录，每个有效记录按自由坐标直接计算图形。能否在有限时间内肯定任意记录的有效性仍待解决。 [编码](Catalogue/README.zh.md)的每条无限路径都产生实际图形，孤立图形全部进入可数稠密表。但有限前缀的表只证明了最终稳定，尚无识别最后一次变化的统一停止准则。[符号构造](Words/README.zh.md)则给出可以直接选择的具体类型，允许任意拼排，每五个字母的目标径向增量和为零。

**由拐点数和转数直接计数。** 记 $2M$ 为拐点数，$N$ 为转数绝对值。在单位生成元下，固定 $0<d<t_*^2$，其中 $t_*\simeq0.38035$。若 $A>A_0,\ \min|S|\ge d A^2,\ M\ge C N^{3/2}$，则 $M,N$ 互素时恰有三种原始图形，否则没有。三种图形都没有旋转项，其中两种都趋于同一椭圆，在支撑返回中却分别是双曲型和椭圆型。[长周期计数定理](Mirror/LongReturns.zh.md)给出该范围内能量不超过 $B$ 的图形数的 $B^{5/6}$ 渐近公式。$A_0,C$ 依赖应力条件，证明没有给出数值阈值。

**孤立、累积和连续变形。** 固定[三图形定理](Mirror/ThreeFamilies.zh.md)中的任一张实际图形，再允许用任意高能量图形逼近。双曲型的一张孤立，短支和椭圆型的一张都可以被逼近。三张都不能沿连续族离开，即使只要求平面点集连续。[椭圆型判据](Tube/Elliptic.zh.md)给出连续的有理数读数，模板处允许无理。[计数篇](Tube/Counts.zh.md)给出每个充分大的最短返回次数下的逼近图形和最近距离首项。[三张图形的应用](Tube/ThreeTypes.zh.md)将两种扭转系数分别归结为角度差和摆方程。

**一个整数决定三件事。** 写 $T=M/(2N)$，$n$ 为最短支撑中的圆盘转数。在 $\log M\le c'_d T$、$T$ 充分大和固定相对应力下，[计数规则](Mirror/LongReturns.zh.md)用 $j=qn-2N$ 同时恢复最短支撑、筛选原始遍历并确定闭合角。$j$ 的范围与 $N^3/M^2$ 同阶。互素且此量趋于无穷时，张数有准确的首项，半径按角度函数的总变差分布。固定适当的 $d$ 后，可以让张数恰为任意给定的非负整数。对非短支，$j=0$ 时图形靠近单椭圆，只改到 $j=1$ 就能在同一组 $M,N$ 和相同的极限轴比下逼近整个圆环。[两角公式](Mirror/ShiftGeometry.zh.md)同时给出位置、应力、切线和曲率按弧长取样的联合分布。

**允许整圈有很大的转数。** 同一应力条件下只限制单段转数 $N/q\le c_d A$，固定 $M,N$ 后[图形至多五张](Mirror/FiveShapes.zh.md)。若放宽到 $c_d A^2$，每张仍有镜面，张数却可以和 $A^2$ 同阶。[张数的上极限](Mirror/Multiplicity.zh.md)还给出中间各幂次的尖锐结果。取另一个固定的应力比下界 $d>t_*^2$，有无穷多组 $M,N$，无需限制单段转数也恰有五张。这些例子的转数和 $A^4$ 同阶。[圆端点的证明](Mirror/CircleEdge.zh.md)用到两个不同的消失阶，径向误差至少含有 $r^{m-2}$，旋转项至少含有 $r^m$。

**转数与应力。** 固定非零转数时，[循环闭合](Cyclic/README.zh.md)和[反射定理](Mirror/README.zh.md)给出临界幂次。若允许转数增长，[新的无镜面构造](Mirror/Unbounded.zh.md)适用于任意预先指定的应力比下界 $d<1$。在每一批里，可以固定转数和拐点数，同时让间隔次序变化。[可区分图形数的对数仍与能量上限的平方根同阶](Mirror/Abundance.zh.md)。每一张都满足普通根和点集孤立的条件。

**镜面失效需要多长的周期。** 在单位生成元下固定 $0<d<1$，要求最小应力大于峰值的 $d$ 倍。峰值在 $[X,2X]$ 时，无镜面解中最小的 $\log(2+N/q)$ 与 $X$ 同阶。[上下界的证明](Mirror/Scale.zh.md)还给出同一组互素整数 $M,N$ 上的两类原始图形。两张有镜面的解将短的支撑重复很多次。另有至少 $\exp(N^\theta)$ 张旋转率非零的孤立图形，最短支撑都是整圈。这里 $0<\theta<1$ 任意预先固定，$\log N$ 与应力峰值同阶，两类的应力比极限与能量首项相同。[定量延拓](Mirror/Continuation.zh.md)允许同宿交角双指数小。[两轴坐标](Mirror/BalancedPassage.zh.md)将停留时间的代价控制在单指数内。

**同一条短弧怎样影响高能图形。** [固定转数构造](Cyclic/README.zh.md)用短弧接合两段高频振荡。[冻结读数的三阶差](Mirror/FrozenCubic.zh.md)说明，径向位移一般不能写成横向参数两端的函数值之差。把这个量沿[两条同宿轨道](Mirror/TwoTails.zh.md)延拓，得到真实的鞍点参数位移。用非零旋转项抵消位移，便得到[新的高应力图形](Mirror/Rotating.zh.md)。给定 $d<1$ 和峰值下限，在足够小的正旋转率范围里任意指定一个开区间，都能找到最小应力超过峰值 $d$ 倍、旋转率落在该区间的闭合解。支撑周期是整圈，且固定精度下仍有指数多张彼此可分的孤立图形。没有证明可以指定单个精确旋转率。

**从椭圆到圆环。** 记 $2M$ 为拐点数，$A^2=\max|S|$，并把相似生成元归一到模长一。只要 $\min|S|/A^2$ 有固定正下界，整圈上 $|S|+|X|^2/(3\gamma)$ 的振幅有界，界不依赖圈数，$\gamma$ 是单位振子的半平方平均值。把平面坐标除以 $A\sqrt{3\gamma}$ 后，设最小应力与最大应力之比趋于 $t_0^2>0$。除一个选定轴比外，[整张图趋于内外半径为 $t_0,1$ 的圆环](Catalogue/Envelope.zh.md)，允许退化成圆。在选定轴比处，一张椭圆旋转任意一段闭角区间所得的并集[全部能够实现](Catalogue/Arcs.zh.md)。还有无镜面孤立图形组成的序列，点集趋于整个圆环，按弧长却几乎都落在同一个椭圆附近。对[极限位置概率](Catalogue/PositionLaw.zh.md)，只有选定轴比的部分可以留下不均匀的方向。$U/(16\pi M^2)$ 的[最佳渐近上界](Catalogue/EnergyWindow.zh.md)至多为 $1.085200110645$，对任意周期统一。这些结论都保留了应力比下界。

**直径与星形集。** 若 $t_0=0$，归一化后的极限图像[恰好是中心对称且关于原点星形的全部紧集](Catalogue/Star.zh.md)，最大半径固定为一。沿曲线跟踪位置和应力产生的椭圆族，可证从中心到每一点都没有空缺。反过来，利用[变半径开链](Catalogue/Steering.zh.md)精确闭合，可同时指定许多不同半径和方向的直径及各自承载的弧长比例。这一行与上段合起来给出了 $A\to\infty$ 时的全部点集极限，仍未解决任意有限能量下的精确枚举。

**从一个点和有限个矩读出形状。** [局部椭圆定理](Catalogue/LocalEllipse.zh.md)只要求有一处大尺度运动接近一张非退化椭圆，就能迫使旋转率指数小。若周期不太长，它还能控制整圈。在最小应力占比趋零时，[直径分布定理](Catalogue/DiameterLaw.zh.md)在明确的周期或转速条件和较弱的最小应力条件下，同时分类图像、位置、应力、拐点和弯曲能的联合极限。按弧长看，先随机选一根直径，再在上面均匀取一点。只知道位置分布即可恢复其余几项。

**不要求最小应力的计数。** 在单位生成元下，若弧长平均的曲率平方趋于无穷，令 $2M$ 为曲率变号次数，$r=\sqrt{|S|}$。有
$$
      \frac{4\sqrt\pi M}{\sqrt U}
           =\frac{\langle r\rangle}{\sqrt{\langle r^2\rangle}}+o(1).
$$
[全部可能的极限](Catalogue/AllMoments.zh.md)为 $U/(16\pi M^2)\to K\in[1,+\infty]$。当最小应力占比趋零并满足文中对数条件时，精确范围为 $[32/(3\pi^2),+\infty]$。仅有总能量趋于无穷不足以应用这个公式。

**只数半单位换向。** 对 $u=(1+2t)^{1/4}k$，在半单位之间的摆动可以全部忽略。只要每个单位对数时间段上的交替组数的 $3/2$ 次方有一致积分界，[全部零点按重数计都有界](Length/Scales.zh.md)。[六次分界](Length/Six.zh.md)还给出不假设这个条件的时间积分估计。

**先累计变号点。** 用 $Z$ 记一圈曲率实际变号的次数，取 $\tau=\tfrac14\log(1+2t)$。只要
$$
       \int_0^T Z^{13/9}\,d\tau=O(1+T),
$$
就有 $L(t)=O(t^{1/4}\log t)$。更弱的[时间平均条件](Length/TimeAverage.zh.md)先在每个单位时间段累计次数。长期累积用 $10/7$ 次方，[从转角恢复长度](Length/Exponential.zh.md)只在邻近时间用 $43/30$ 次方和一个对数因子。两者都低于[瞬时导数的尖锐幂次](Length/Packets.zh.md) $3/2$。若每个单位时间段的累计次数一致有界，则全部曲率零点数按重数计也一致有界。

**只在出现零应力点时检查曲线。** 写 $P=\sqrt U,\ r=L/P$。把长度为 $r$ 的窗口沿曲线滑动，用实值切角的增量，置
$$
 W=P-\frac1r\int_0^L|\theta(s+r)-\theta(s)|\,ds .
$$
若变号点数无界，对每个充分大的整数 $K$，都存在一次[越过阈值的时刻](Length/Entries.zh.md)，当时有 $k=k_s=0$ 的点，且 $W\ge c K^{9/16},\ U\ge c^2 K^{9/8}$。特别地，只在出现零应力点的时刻控制 $W$，就等价于所有曲率零点的总数有界。[幂次计数](Length/PowerZeros.zh.md)的证明依次使用[局部能量和解析半径](Length/LocalZeros.zh.md)、[材料时间圆盘](Length/TimeDisk.zh.md)与[沿弧延拓](Length/Sideways.zh.md)。最后一步在曲率极小处按长弧计数。

**什么样的耗散能控制整条曲线。** 在长度为 $r^4$ 的任意时间段 $I$ 上，[全长估计](Length/Average.zh.md)给出
$$
 \max_I L\le C\left(L(\min I)+
           \iint_I\frac{F^2}{\sqrt{r^{-4}+R^2}}\,ds\,dt\right),
$$
其中 $R$ 为应力大小。统一常数下不能将权重换成高应力处的 $o(1/R)$，即使只考虑转数一的嵌入图形。达到这一量级的是[前两段能谱](Bands/README.zh.md)中的小周期嵌入解。把 $I$ 取为相邻的时间加倍区间，[终时检验](Length/Terminal.zh.md)只需上式的积分为 $O(r\log r)$。原项目任意转数的例子恰好达到这个阶，并可从耗散读出对数系数。对所有解的统一时间阶数仍待证明。

**原曲线进入新区域的代价。** [半平面局部估计](Length/Travel.zh.md)和[直线两侧的往返](Length/Crossings.zh.md)适用于任意时间段。设经过时间为 $h$、弯曲能损失为 $D$、终时总绝对曲率为 $B$。新伸出初始凸包的距离至多 $C(hD)^{1/3}$，原曲线净增的长度至多 $C(hD B^2)^{1/3}$。证明只在原曲线上积分，自动处理应力零点和重复绕行。第一项的量级由[无镜面过渡解](Transition/README.zh.md)达到。第二项仍需控制小折返才能得到普遍的对数上界。

**应力与时间演化。** [过零时的应力](Length/Stress.zh.md)把趋圆判据和拐点计数联系起来。即使每个拐点都是简单的，也要区分两种情况。高能时若应力足够接近常值，归一化长度有界。能达到对数增长的解则必须反复出现足够大的应力起伏。对于原项目的[正应力相位极限](Length/Regularity.zh.md)，应力与位置平方和满足[带负平方项的热方程](Length/Heat.zh.md)。极限直径为 $O(t^{1/4})$。[最远点判据](Length/Radius.zh.md)给出趋于固定非退化椭圆的充要条件。把位置按四次根归一化后，只要沿去向未来的一列单独时刻，相位导数的三次矩保持有界，整条未来就向一张固定椭圆收敛。若在趋零端也有这样的一列时刻，整条有效流必沿同一张椭圆伸缩。证明用[一端给大小、另一端给方向的方程](Length/TwoEnds.zh.md)排除两张良好切片之间的应力塌陷。

**从随时间退化的曲线中找直径。** 若不趋于非退化椭圆，设归一化的应力与位置平方和的最大值趋于 $m$。当 $m>0$ 时，[每个充分晚的时刻都能找到逼近一条完整直径的相位段](Length/Diameter.zh.md)。它在直径上的相位密度是 $\sqrt{m-x^2}\,dx$。如果 $m=0$，归一化位置一致趋于原点，归一化长度却趋于无穷。对所有正应力相位解，归一化可见长度的下极限至少为 $4\sqrt{\mathcal P/\pi}$，常数最佳。这个分类还没有判定两种退化行为是否都可发生。

**同一条直径给出一般流的上界。** [在弯曲能坐标中保留次序地取样](Length/OrderedSamples.zh.md)，再对[小应力误差](Length/SmallStress.zh.md)按两种尺度求和，可以同时处理空间零应力与时间上的瞬时损失。高频极限中，把相位按应力从高到低排列，任意前段的[应力积分](Length/WeakPeak.zh.md)和[弯曲能](Length/DiameterMass.zh.md)都不超过同相位上界的一条直径从中心向两端的对应值。对[实际闭曲线](Length/FreePeak.zh.md)，在 $L_0 E_0\to\infty$ 时，归一化最大应力超出该剖面峰值的部分在每个正时间起点以后的整个时间轴上趋于零，范数取 $L^3$。该估计不要求后续长度有界。它允许低应力处累积长度，也允许瞬时尖峰。

**从初始长度估计能量衰减。** 写 $E=\frac12\int k^2ds$。对任意平面闭合流，$L_0 E_0\to\infty$ 时有
$$
                 E(t)/E_0\le(1+4C_* t E_0/L_0^3)^{-1/4}+o(1),
      \qquad C_*=(4374/3125)\pi^2\gamma .
$$
绝对误差对初值和时间一致。这里可以在任意时刻重取初值。它给出高能量下的[半衰期上界](Length/Bending.zh.md)，没有对后续长度或应力作假设。若主项已经很小，绝对误差可能较大，所以它不能直接推出普遍的对数上界。

证明先用[存活路径](Length/ZeroStress.zh.md)、[方向测试](Length/DirectionalTests.zh.md)与[参数收缩](Length/Compression.zh.md)去掉原有小应力加权耗散的假设。然后在[只用时间段长度上界](Length/HighFrequency.zh.md)时排除大应力尖峰的影响。最后把原项目的多尺度估计与[环面上的位置记录](Length/Torus.zh.md)结合，去掉后续长度上界。与[自相似图形的能量](Catalogue/EnergyWindow.zh.md)相同，连接快振子与可见曲线的是应力方向、振子相位和同一个平均常数 $\gamma$。

## 核验范围

- [同向开弧](Circular/Excursions.zh.md)的解析参数、区间积分和横截导数由[独立程序](Circular/excursions.py)核验。[三阶导数程序](Circular/scatter.py)验证两个首个非零系数。[开链程序](Circular/residues.py)核验旋转率的分离。[射击程序](Circular/height.c)覆盖全部出发相位，核验最低点单调性及首次返回的代价下界。[连续旋转率的核验](Circular/RotationCheck.zh.md)还覆盖无界参数区间。[十七个模块的 168 条 Lean 定理](Circular/Lean/README.md)包括整线开弧的曲率下探、任意双向序列的一致逆界、大应力窗口截断、复乘积守恒、任意有限链消元、二频率方程中交换二次方程根的代数矛盾、曲率半单位处的局部微分排除和指数多项式的导数分离。

- [异向连接的核验](Circular/SwitchCheck.zh.md)用 368 组任务检查两种连接的唯一性及另两种速度的排除。可单独复算[区间表](Circular/switches.txt)。[二十条分段估计](Length/Lean/TwoPassages.lean)和[十三条配对定理](Circular/Lean/SwitchMatch.lean)分别覆盖积分、停止条件和从截面符号到匹配的推理。
- [两段能谱](Bands/Verification.zh.md)覆盖 38,880 个初始盒，处理 21,798,028 个节点。7,355 个参数格的存在性与导数界用整数和有理数检查。[11 条 Lean 定理](Bands/Lean/README.md)核验力与应力的原函数、交换端点、单峰和单调函数的计数等步骤。[另九条](Bands/Lean/Count.lean)核验有理数区间中首次出现的分母、残差修正和割线估计。

- [不变圆盘](Catalogue/Disks.zh.md)由可逆性和逐次改换坐标构造。[八条 Lean 定理](Catalogue/Lean/README.md)核验单向穿越、振幅、矩不等式等步骤。[有理数程序](Catalogue/window.py)验证最佳系数的数值范围。
- [长轴方向的十条 Lean 定理](Catalogue/Lean/Axis.lean)检验净偏转的系数、简单极点的例外个数、标记间距与前缀误差。完整的同宿轨道与闭合证明见[解析稿](Catalogue/Excursion.zh.md)。
- [星形极限的九条 Lean 定理](Catalogue/Lean/Star.lean)验证连通纤维如何填满射线及长链递推的一致逆估计。[三个过渡的导数界](Catalogue/Differentials.zh.md)使用复圆盘上的时间积分和实轴无穷尾估计。
- [局部椭圆的九条 Lean 定理](Catalogue/Lean/LocalEllipse.lean)检验首项消去、修正商和接触判别。[直径分布的七条](Catalogue/Lean/DiameterLaw.lean)检验端点恢复、矩常数、比值范围及曲率零点的代数界。
- [支撑返回的六组整数证书](Tube/Verification.zh.md)检验闭合、线性秩与横向谱。[四个 Lean 定理](Tube/Lean/README.md)排除了任意长的近邻周期列。
- [第三能级的傅里叶证明](ThirdLevel/Fourier.zh.md)在两个端点共检查 [1,682 个末端小盒](ThirdLevel/fourier.txt)。[七个 Lean 定理](ThirdLevel/Lean/README.md)核验端点归约和耗散推论等代数步骤。
- [第三能级的区间核验](ThirdLevel/README.zh.md)覆盖 1,008 个初始盒，处理 2,623,222 个节点。两个局部候选都交给同一条伯努利双扭线唯一性引理。
- [单次过渡](Transition/README.zh.md)和[多次过渡](Words/README.zh.md)分别检查 1,823 个和 5,698 个闭区间。核验只发生在固定的冻结方程上。任意大的物理尺度和字串长度由解析估计处理。
- [固定非零转数](Cyclic/Verification.zh.md)使用三种尾部校正和 12 个边界面，178 个子面全部通过。[循环配对 Lean 核验](Cyclic/Lean/README.md)包含角度和相位的代数消去、边界符号和对任意循环长度同时求解。
- [无界转数的证明](Mirror/Unbounded.zh.md)使用一次返回和同宿轨道的解析延拓。[95 条 Lean 定理](Mirror/Lean/README.md)核验标准映射的变分、冻结方程的三阶消元、两端导数的收敛与分离、共振系数比较、对数矩界、圆盘最大模原理、偏移整数与两角的共振条件、长段相接时的中性位移和字串原始性等步骤。[区间程序](Mirror/frozen_cubic.py)核对一处三阶量的严格符号。
- [复匹配证明](Mirror/README.zh.md)使用旧稿的局部解析估计，配合[整数程序](Mirror/cone.py)核验所需的非零性。这个程序也给出两篇过渡稿所用的振子常数。
- [多段闭合的 Lean 核验](Words/Lean/README.md)包括任意维数的配对方程、误差计算和原函数恒等式。定理明确保留解析误差与区间估计为输入。
- [转角判据的七个 Lean 定理](Length/Lean/README.md)包括八次多项式在无穷区间上的严格正性和任意有限块的估计。[另七条 Lean 定理](Length/Lean/StressCap.lean)核验过零应力判据中的标量估计。转弯数的[最坏瞬时增长](Length/Packets.zh.md)使用解析构造。
- [相位与弯曲能的十八条 Lean 定理](Length/Lean/README.md)包括收缩与截断的标量不等式、变分常数的计算及几乎处处微分不等式的时间积分。环面紧性、带损失的运输和空间变分证明仍为书面论证。
- [转向的四条 Lean 定理](Length/Lean/Turning.lean)包含倍增时间段上的积分比较。[平方和的十条 Lean 定理](Length/Lean/Heat.lean)核验移动坐标下的热方程、紧空间上的最大值比较及收敛证明中的定量步骤。[半径判据的八条 Lean 定理](Length/Lean/Radius.lean)核验三次矩积分、对数耗散的系数与两端估计的合并。[直径的七条 Lean 定理](Length/Lean/Diameter.lean)核验接触点、加权对数、相位积分与长度常数。
- [有序取样的六条 Lean 定理](Length/Lean/OrderedSamples.lean)包括插入一点后的有限求和。[弱比较的七条](Length/Lean/DiameterMass.lean)核对平方根耗散、直径积分及角度如何补偿最弱端的径向亏损。[原曲线的五条](Length/Lean/FreePeak.lean)核对峰值幂次及积分估计。
- [局部估计的八条 Lean 定理](Length/Lean/Travel.lean)核验应力与弯曲能恒等式、弧长下界和分层迭代。[投影比较的七条](Length/Lean/Crossings.lean)核验无交叉分组、间隙计数与空间积分。
- [带权穿越的六条 Lean 定理](Length/Lean/WeightedTravel.lean)核验关键幂次及从无穷迭代中消去初值。[应力积分的十二条](Length/Lean/Charge.lean)核验局部平衡、平方项和 $5/16$ 的耗散下界。
- [最佳权重的十一条 Lean 定理](Length/Lean/Average.lean)核验双重周期平均、相邻尺度和应力尖峰的边界项。[终时检验的九条](Length/Lean/Terminal.lean)核验尺度原函数、时间迭代和系数的标量步骤。
- [变号次数的时间积分](Length/Lean/TimeAverage.lean)和[指数核](Length/Lean/ExponentialWindow.lean)各有十二条 Lean 定理，包括正则化极限、左右两侧系数和下水平弧上的积分比较。
- [半单位换向的八条 Lean 定理](Length/Lean/Scales.lean)验证二倍频率求和等步骤。[位置通量的十二条](Length/Lean/Flux.lean)和[六次分界的十三条](Length/Lean/Six.lean)验证微分、拼接和圆心变化的误差抵消等步骤。[有限检查](Length/FluxCheck.zh.md)独立覆盖两个紧集，在 O2 与 O3 下逐行比较了 344 条记录。
- [一次换向的二十五条 Lean 定理](Length/Lean/Passage.lean)证明从曲率零点到圆附近的单侧积分不等式，包含任意大的起点斜率、最后一次到达上界的选取和旋转剖面的原函数。
- [混合窗口的七条 Lean 定理](Length/Lean/Defect.lean)核验双端点微分、系数抵消及带耗散的时间积分。[圆周极限的十条](Length/Lean/CircleLaw.lean)核验平方曲率方程、变号拐点求和及增长系数等步骤。[开曲线的五条](Length/Lean/Fronts.lean)包括在总质量可能无穷的测度空间上证明同向末端抵消。[过阈值的十四条定理](Length/Lean/Entries.lean)核验局部通量、长弧求和、按计数选择时间区间和能量下界。
- [椭圆型判据的九条 Lean 定理](Tube/Lean/Elliptic.lean)核对两段转角的漂移、通过有理数读数排除局部连续变形及计数的代数估计。[另五条](Tube/Lean/Pendulum.lean)核验体积行列式、摆方程缩放和扭转符号。
- [交点配对的 Lean 核验](TangentLines/Lean/README.md)包括单层计数和连续时间比较。其余新增论证的状态见各篇正文。

这些研究稿没有经过独立同行评审。原有 [Lean 完成清单](../OpenProblems/Completion.zh.md)的范围不包含本目录。C 程序的回放依赖文中所述浮点模型、编译器和误差推导。

## 在一个临时目录复算全部有限检查

[复算入口](replay_all.py)使用 Python 3、python-flint 0.9.0 和支持向量扩展的 C 编译器。按本目录中的相对路径调用脚本，程序会自行创建临时目录，逐一比较参考表。需要支持 x86-64-v3 的处理器。

~~~sh
python -m pip install python-flint==0.9.0
python -B replay_all.py --cc clang --jobs 4
~~~

Windows 上也可用随 Lean 分发的编译器。

~~~powershell
python -B replay_all.py --cc leanc.exe --jobs 4 --opt O2
~~~

原有检查分别用 O3 和 O2 复算。加入同向开弧、三阶系数和开链旋转率后又用 O3、三个并发任务完整复算，全部检查通过。零旋转及连续旋转率的射击核验分别以 O2 和 O3 复算，覆盖统计一致。计算时间不参与比较。该脚本不调用 Lean，Lean 项目与编译记录见[同向开弧](Circular/Lean/README.md)、[单周期能谱](Bands/Lean/README.md)、[全周期估计](Catalogue/Lean/README.md)、[多段闭合](Words/Lean/README.md)、[循环闭合](Cyclic/Lean/README.md)、[交点配对](TangentLines/Lean/README.md)、[图形孤立](Tube/Lean/README.md)、[反射边](Mirror/Lean/README.md)、[相邻大转角](Length/Lean/README.md)和[第三能级](ThirdLevel/Lean/README.md)。
