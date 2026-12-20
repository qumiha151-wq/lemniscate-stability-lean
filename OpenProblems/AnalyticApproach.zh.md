# 从曲率和弧长出发的解析证明

[各问题进度](README.md) · [Miura 与 Wheeler 的原问题](https://arxiv.org/html/2404.12619v3#S1.SS2)

以下用 $s$ 表示弧长，$k$ 表示带符号曲率，$T,N$ 表示单位切向和左法向。令

$$
F=k_{ss}+\frac12 k^3,\qquad E=\frac12\int k^2\,ds,\qquad D=\int F^2\,ds .
$$

自由弹性流的法向速度是 $-F$。下面采用归一化弯曲能量 $U=2LE$。通过比较曲率，可以同时研究形状和长度。

## 是否存在比四次根长得更快的闭曲线？

**有。** 这份研究稿给出更一般的构造。预先指定任意整数 $n$，可以让一条光滑闭合浸入曲线一直保持转数 $n$，每一时刻恰有六个简单拐点，并满足

$$
  \lim_{t\to\infty}\frac{L(t)}{t^{1/4}\log t}=2^{5/4}\omega,
  \qquad 0.115035<\omega<0.115036 .
$$

这里转数是切向量沿曲线走一周净转过的圈数，允许曲线有自交。常数 $\omega$ 表示一个旋转轮廓的角速率大小，对所有 $n$ 相同。结论是存在性，不能据此判断一个任意给定初值的增长率。

### 为什么会多出一个对数？

先把位置除以 $(1+2t)^{1/4}$，再用对数时间 $\tau=\tfrac12\log(1+2t)$。在这个尺度，构造中的曲线留在一个有界圆盘内。它的两端接近同一个单位圆，绕行的方向相反。连接两端的轮廓在旋转，两个近圆部分的长度都以接近 $\omega$ 的速率增加。转数只看到两个相反方向的差，弧长则把它们相加。恢复原尺度时，线性增加的 $\tau$ 就成为额外的对数因子。

### 如何从无限长的轮廓得到一条真正的闭曲线？

1. [旋转轮廓](LengthGrowth/Research/RotatingFront/RotatingFront.md)由四个常微分方程确定。原方案只需两个整数作为输入，[检查程序](LengthGrowth/Research/RotatingFront/check_front.py)用[整型多项式运算](LengthGrowth/Research/RotatingFront/front_data.py)重新生成 896 个小段并核对误差。两端无限长的部分用解析估计处理。
2. [在增长区间上求解](LengthGrowth/Research/RotatingFront/LogarithmicClosedFlow.md)。允许调整初始曲率，在加权函数空间里一次求出整个时间半轴上的解。这样无需假设旋转轮廓能吸引所有附近的初值。反射闭合条件只需在起点施加。
3. [指定转数](LengthGrowth/Research/RotatingFront/AllTurning.md)。把两边参考长度之差选成 $n\pi$，再改变两小段初始曲率，分别控制端点转角差和两条法线间的距离。这两条法线重合后，在实际平面里就是一条固定直线。把弧沿它反射再反向走一遍，得到所需闭曲线。

这也说明在[曲率变号次数有界时](LengthGrowth/Research/FiniteSignChanges/FiniteSignChanges.md)，已有上界里的对数因子不能去掉。[斜率判据](LengthGrowth/Research/RotatingFront/ActiveSlopes.md)则表明，对曲率较大的弧段，如果零点处的归一化斜率平均值足够小，仍能得到四次根上界。

**核验程度。** [英文合并稿](LengthGrowth/Research/RotatingFront/LogarithmicGrowth.tex)是研究稿。[证明范围](LengthGrowth/Research/RotatingFront/Verification.md)区分了整数计算、解析证明和 Lean 验证。Lean 已检查[非线性方程组的求解步骤](LengthGrowth/LengthGrowth/ActualFlow/RotatingImplicit.lean)、[两个初始调整方向](LengthGrowth/LengthGrowth/ActualFlow/RotatingTwoModes.lean)、[端点反射与转数](LengthGrowth/LengthGrowth/ActualFlow/TurningJoin.lean)和[长度极限](LengthGrowth/LengthGrowth/ActualFlow/TwoEndGrowth.lean)。[早期的 Lean 定理](LengthGrowth/Research/RotatingFront/Matching.md)把整条旋转轮廓的存在性归结为一张有限表。每个小段只需用一次带权积分估计，权函数 $P(t)=1+4t^2$ 满足 $\int_0^t P(r)\,dr\le P(t)/2$。同一论证可以处理全部小段。无穷远处用两个实二维平面求解线性方程，再用收缩映射处理非线性项。给定表和符号条件，Lean 还能证明轮廓恰有三个简单零点，正半轴唯一的零点在 $(2.5,2.625)$ 内。

原来这张表的完整验证依靠独立的整数程序和书面论证。下面的短证明已经在 Lean 中完成轮廓的构造。[转数为零的闭合光滑流](LengthGrowth/LengthGrowth/ActualFlow/SmoothOutcome.lean)已在 Lean 中无条件构造。[三个简单零点的证明](LengthGrowth/Research/ProfileZeros/README.zh.md)只增加一对权重。[实际流的六个简单拐点](LengthGrowth/Research/SixFlow/README.zh.md)已随长度增长定理一起证明。指定任意转数的双端构造仍只核验了部分步骤。

**更短的轮廓证明。** [两参数射击法](LengthGrowth/Research/RotatingFront/ShortShooting.md)只需追踪到弧长 48。两列变分分别记录改变初始斜率、角速度后终点怎样移动。终点的两个偏差给出一个收缩映射，压缩因子小于 $1/5$。找到不动点后，就能接上趋向圆形的无穷长尾部。[独立有理数程序](LengthGrowth/Research/RotatingFront/short_shoot.py)只用 64 段，无需计算长程矩阵乘积或逆矩阵。

估计尾部时，线性方程在两个实平面上都化为 $k'=p,\ p'=-vk+2hp$。二次型

$$
 D=vk^2-2hkp+p^2
 \quad\text{满足}\quad D'=2hD.
$$

初始投影和这个等式直接给出每个平面上 $3e^{ht}$ 的增长界。[Lean 的实平面证明](LengthGrowth/Research/RotatingFront/RealPlanes.md)已将这个界接入[射击与拼接定理](LengthGrowth/LengthGrowth/ActualFlow/RealPlaneSharp.lean)。[有限区间的解析比较](LengthGrowth/Research/RotatingFront/FiniteComparison.md)用同一个不等式同时控制轨道误差和参数变化产生的误差。三次项在能量求导时互相抵消，因此轨道的全局存在性可以先于计算独立证明。

**所有有限数据都已通过 Lean 内核。** 对每组残差多项式，把系数顺序反过来与原多项式相乘，中间一项就是平方和。用这个恒等式和两次整数求值，Lean 逐段验证全部 64 组系数与 63 个接点，再由收缩映射选出正确的初值。[完整的旋转轮廓定理](LengthGrowth/LengthGrowth/ActualFlow/ShortBalanced.lean)不再带有任何输入条件，复核时也无需信赖生成数据的程序。

**由轮廓直接重建曲线。** [几何证明](LengthGrowth/Research/RotatingFront/RotatingImmersion.md)只需先积分一次曲率得到单位切向量 $T$，再用 $X=(G-iF)T/(1/2-i\omega)$ 得到位置。对 $X$ 求导即得 $X'=T$。这使得曲线转动的方向、弧长因子和真实法向速度都能从位置函数算出。Lean 已证明[全时间运动定理](LengthGrowth/LengthGrowth/ActualFlow/ShortImmersion.lean)，包括非周期性、材料点的重新标记和无限区间积分平衡律。闭曲线长度反例还需把这个实线解接到随时间变长的有限区间，再证明反射闭合及长时间误差控制。

原来 896 段的路线独立保留。它的长程矩阵核验也能用[14 个相邻转移和 15 个对角块](LengthGrowth/Research/RotatingFront/CompactGreen.md)代替逐对检验。两种方法给出的轮廓都可用于后续构造，无须断言两次所得轮廓相同。

## 什么时候能确定极限形状？

只要有一个时刻 $U\le4\pi^2+74$，把曲线除以当时的长度并让时间趋于无穷，极限只取决于转数 $n$。转数指沿曲线走一周时切向量净转过的圈数。这里允许对曲线重新参数化。

| 转数 | 单位长度下的极限形状 | $L(t)/t^{1/4}$ 的极限 |
| --- | --- | --- |
| $0$ | 一次覆盖的伯努利双扭线 | $30^{1/4}L_B$ |
| $1$ 或 $-1$ | 一次覆盖的圆 | $2^{1/4}2\pi$ |

这里 $L_B=4\int_0^1(1-r^4)^{-1/2}\,dr$。该能量上界排除了其他转数。对于自相似解，归一化形状保持不变，因此在这个范围内也完成了分类。

[英文合并文稿](LengthGrowth/Research/NashDeficit/TwoShapes.tex) · [主证明](LengthGrowth/Research/BernoulliBall/BernoulliBall.md) · [曲率展开的 Lean 验证](LengthGrowth/LengthGrowth/ActualFlow/BernoulliExpansion.lean)

零转数的关键例子是欧拉八字形。它的 $U$ 比伯努利双扭线低，因而趋向双扭线时 $U$ 最终要超过初值。为此，把两条曲线都缩放到长度 $2\pi$，沿其中一条移动弧长起点，计算曲率之差的最小均方根 $R$。证明给出两步估计。

* [从弯曲能量到曲率距离](LengthGrowth/Research/BernoulliBall/Initial.md)给出 $R<0.324$。
* 若 $R\le0.325$，取归一化时间 $d\tau=(2\pi/L)^4dt$，就有 $R(\tau)^2\le R(0)^2e^{-3\tau/2}$。这个条件本身也适用于更高能量的零转数初值。

这部分用有理数运算检验固定的矩阵和傅里叶系数界，无需模拟演化。展开、误差吸收和条件性的长度推论已有 Lean 证明。[二次和三次项的估计](LengthGrowth/Research/BernoulliBall/SpectralBounds.md)及其余几何步骤尚未全部转为 Lean。完整极限结论是研究稿中的书面证明。

## 任意非零转数的长度界

当 $n\ne0$ 时，令 $\delta=U-(2\pi n)^2$。若有一个时刻 $s$ 满足

$$
 \delta(s)\le8\pi+12\sqrt{1+16n^2},
$$

则

$$
 \lim_{t\to\infty}\frac{L(t)^4}{t}=2(2\pi n)^4.
$$

**从实际曲线到这个极限的证明已通过 Lean。** 以该时刻为新的时间起点，令 $T=(2L(0))^4/(36(2\pi n)^4)$，还得到 $\delta(t)\le\delta(0)(T/(T+t))^{1/18000}$。指数与转数和初始尺度无关。光滑形状收敛仍采用书面论证。

[定量证明](LengthGrowth/Research/NashSharp/NashSharp.md) · [任一时刻满足条件即可的 Lean 定理](LengthGrowth/LengthGrowth/ActualFlow/NashSharp.lean) · [核验记录](LengthGrowth/Research/NashSharp/NashSharpVerification.json)

核心是一个与曲线无关的不等式。设 $u$ 为非恒零、均值为零的实周期 $C^1$ 函数，周期为 $L$。积分均取一个周期，令

$$
 z=\frac{L\int u^4}{(\int u^2)^2},\qquad q=\frac{L^2\int (u')^2}{\int u^2}.
$$

则 $q\ge 3z^2+4\pi z+3$。最后的 $3$ 来自一次正负转换。用函数的正部和负部分别确定一个高度，沿参数圆从一个高度到另一个高度至少有两条弧，两段弧都对导数积分有贡献。把这个不等式用于减去平均曲率后的函数，即可排除能量上升。

[解析证明](LengthGrowth/Research/NashDeficit/NashDeficit.md) · [周期不等式和实际流的 Lean 定理](LengthGrowth/LengthGrowth/ActualFlow/NashDeficitTurn.lean) · [核验记录](LengthGrowth/Research/NashDeficit/NashDeficitVerification.json)

## 闭合膨胀曲线可以趋于什么形状？

**可以趋于一条短长轴比约为 0.38035 的椭圆。** 对每个充分大的正整数 $j$，有一条转数为 1、无自交、有 $4j$ 个简单拐点的纯膨胀曲线。缩放整族曲线并令 $j$ 趋于无穷，位置趋于这条非圆椭圆。沿时间观察其中任何一条曲线，它保持自己的形状。这里没有断言椭圆本身是自相似解。

按[实际缩放弧长](SolitonClassification/Research/ArcEllipse/README.zh.md)观察，每个有界区间上的位置一致收敛。极限曲线速度为 $\gamma<1$，原曲线速度为一，导数之间的距离至少是 $1-\gamma$。

观察[整个闭合周期的图像](SolitonClassification/Research/WholeImages/README.zh.md)时，精确半转族趋于椭圆周线。若每段支撑转角的既约分母趋于无穷，整条曲线的图像趋于闭圆环。这两种极限可以有相同的应力比。

若允许转数增大，最小应力与峰值之比可以趋于 $(0,1)$ 中的任意值。Lean 已验证[整列构造和转角下界的可达性](SolitonClassification/Research/AllRatios/README.zh.md)，包括角度函数的临界点。

另外，转数与拐点数不能唯一决定形状。可以构造两条闭合膨胀曲线，它们的转数相同，简单拐点数也相同，但最小应力与最大应力之比不同，因而缩放、平移、旋转或反射都不能使它们重合。Lean 还证明了[任意相似变换后至多有有限个公共点](SolitonClassification/Research/DistinctImages/README.zh.md)。

[七节完整英文文稿](SolitonClassification/Research/HighStress/EllipticLimits.tex) · [轴比的选择与构造](SolitonClassification/Research/HighStress/SelectedEccentricity.md) · [相同转角的两支解](SolitonClassification/Research/HighStress/AngleSplitting.md) · [有界转角的必要条件](SolitonClassification/Research/HighStress/BoundedRotationLaw.md)

### 为什么会出现椭圆？

把自相似运动的中心移到原点，令膨胀率为 $a>0$、旋转率为 $b$，选尺度使 $a^2+b^2=1$。应力向量 $S=(k^2/2)T+k_s N$ 满足 $S_s=FN$。在 $A^2=\max |S|$ 很大时，位置和应力的变化比曲率的振荡慢。取 $Y=X/A$、$W=S/A^2$。在极限应力不为零的区间上，取 $\Pi=W/\sqrt{|W|}$ 并改变时间参数，得到

$$
 Y_\sigma=\gamma\Pi,\qquad \Pi_\sigma=-Y/3,\qquad \gamma>0.
$$

这就是平面简谐振子。其轨迹可以是椭圆，也可以退化为线段。确定轴比还要再算两阶校正，并证明真实曲线在选定的两个反射点之间恰好转过直角。这里用解析积分与隐函数定理完成闭合。

- [旋转率与膨胀率之比有普适上界](SolitonClassification/Research/HighStress/UniversalPitch.md)，所有非圆闭合解均适用。
- [应力很大时](SolitonClassification/Research/HighStress/SmallPitchLimits.md)，该比值趋于零。若最小应力至少是最大值的某个固定正比例，还得到[指数估计](SolitonClassification/Research/PitchLimit/README.zh.md)。Lean 证明对任意周期支撑成立，使用应力对数的周期积分处理共振项。
- [短周期分类与拐点数下界](SolitonClassification/Research/HighStress/ShortPeriodClassification.md)区分了圆极限的短周期分支和更长的周期。一般分类还需处理应力接近零和周期不受控等情形。

**验证范围。** Lean 已验证[实际曲线的椭圆或直径极限](SolitonClassification/Research/Limits/README.zh.md)、[振子的严格矩界、轴比方程和三次漂移的角度积分](SolitonClassification/Research/Oscillator/README.zh.md)。[二阶平均的六个系数及真实周期的精确积分约束](SolitonClassification/Research/SecondDrift/README.zh.md)也已在 Lean 中推导。[最小应力判据与轴比选择](SolitonClassification/Research/AxisChoice/README.zh.md)已在转角为半圈整数倍且周期或转角有界时，将圆形极限限定在双拐点支撑族。对转角允许偏离半圈整数倍的周期，Lean 已验证[二阶转角极限](SolitonClassification/Research/RotationLaw/README.zh.md)，包含圆形端点。[拐点数归一化的公式及逆向估计](SolitonClassification/Research/BoundedAngle/README.zh.md)无需预设极限椭圆。选定轴比的真实闭合族的存在性仍需验证。

## 固定转数与拐点数，还有多少种形状？

让曲线只走一个最短闭合周期，取转数为正的方向。记转数为 $N$，拐点数为 $2M$。设 $A^2=\max |S|$，应力比为 $\min |S|/A^2$。固定 $N$ 和任意 $\delta\in(0,t_*^2)$，其中 $t_*\approx0.38035$ 是上面的极限椭圆轴比。考虑 $A$ 足够大且应力比至少为 $\delta$ 的曲线。

- **无需对称假设**，$M,N$ 必须互素。曲线恰有 $M(N-1)$ 个自交点，每个交点只有两条分支，且切线不同。特别地，$N=1$ 时无自交。
- **要求镜面对称时**，对每个充分大且与 $N$ 互素的 $M$，恰有三种不同形状。它们都只作等比例膨胀。一种的位置极限是圆，另两种有相同的非圆椭圆极限。不同起点、方向、平移、旋转、镜像和缩放不重复计数。

### 能从方程本身推出镜面对称性吗？

**在本节范围内，新的研究稿给出了肯定答案。** 预先固定任意正整数 $N$。对充分大的应力峰值 $A^2$，如果最低应力至少为 $\delta A^2$，则每条这样的原始闭合自相似解都有镜面对称性，并且只膨胀、不旋转。应力条件还可放宽到 $\min|S|>K A^{2/3}$，其中 $K$ 取决于 $N$ 且足够大。因而每个充分大且与 $N$ 互素的 $M$ 对应的全部形状恰有三种。这个结论不覆盖任意能量、零转数或者应力很低的情形。

困难在于两条曲线可能在所有通常的幂次近似里都相同。先用[同一个实变量](SolitonClassification/Research/HighStress/MirrorDefect.md)标记从哪一段开始绕行。闭合条件剩下一个周期函数，变化量随绕行次数呈指数级缩小。只估计变化量有多小，无法判断函数有多少个零点。

关键是证明第一个允许出现的傅里叶系数不能消失。把这个实变量延伸到复数域，在[极限椭圆的复临界点](SolitonClassification/Research/HighStress/ComplexStrip.md)附近放大，得到一个[与具体转数无关的方程](SolitonClassification/Research/HighStress/InnerScattering.md)。它给出一次经过该区域后相位的改变。多次经过时，前面的相位改变会相互抵消，还需要追踪更小的[能量变化](SolitonClassification/Research/HighStress/EnergyScattering.md)。这样得到的递推式只含正分母

$$
  2-2\cos(2\pi m j/n),\qquad 1\le j<n,\quad \gcd(m,n)=1 .
$$

这里 $n$ 表示一个最短支撑周期中应力方向转过的半圈数，$m$ 是相应的快振荡周期数。把公共的复数相位提出来，递推式中各项同号，第一项可能非零的谐波就一定非零。在它主导的范围内，一个周期中每个水平值至多出现两次。已经构造出的两种非圆椭圆极限形状占满了这两个位置。加上圆极限的一种，得到三种。

[单次经过的论证](SolitonClassification/Research/HighStress/SinglePass.md) · [任意固定次数的论证](SolitonClassification/Research/HighStress/MultiplePass.md)。这部分是研究稿。[相位检验](SolitonClassification/Research/HighStress/verify_inner_modes.py)和[能量检验](SolitonClassification/Research/HighStress/verify_energy_modes.py)只涉及同一个振子的系数，转数改变时可以复用。Lean 已验证[首模余项](SolitonClassification/SolitonClassification/InnerLimit.lean)、[正分母](SolitonClassification/SolitonClassification/CoprimeCosine.lean)、[递推式的定量下界](SolitonClassification/SolitonClassification/Resonance.lean)和[根的个数上界](SolitonClassification/SolitonClassification/TwoExtrema.lean)。复域延拓、内外解匹配和几何对应仍是书面论证。

用一个共同的周期估计就能判断有没有重复绕行。固定步数 $d$。若返回映射在一个凸邻域上的微分充分接近同一个 $I+B$，且 $B^2=0$，则落在这个邻域里的 $d$ 步周期只能是同一点的重复。把这个估计用于带小误差的返回，还能对齐曲线的各圈。两圈快相位相反时，最低阶近似给出相切。再计算一阶，位移差正比于切向角在两个拐点之间的变化量，这个角差恰好是 $\pm\pi$，从而可以确定交点数。

[完整分类条件](SolitonClassification/Research/HighStress/ThreeShapes.md) · [自交分析](SolitonClassification/Research/HighStress/CrossingCount.md) · [合并英文稿](SolitonClassification/Research/HighStress/ThreeShapes.tex)。Lean 已证明[周期估计](SolitonClassification/SolitonClassification/ShearReturn.lean)、[由返回条件推出互素](SolitonClassification/SolitonClassification/PhaseCoprime.lean)、[半周期积分](SolitonClassification/SolitonClassification/CrossingSplit.lean)和[三次方程的扰动定理](SolitonClassification/SolitonClassification/CubicCrossing.lean)。从实际几何到这些条件还需要书面证明。[验证记录](SolitonClassification/Research/HighStress/ThreeShapesVerification.json)

### 应力比趋于零时会怎样？

转数有界时，一旦应力比趋于零，必有 $\min |S|=O(A^{2/3})$。确实存在转数为 1 的一族闭合膨胀曲线，缩放后的极限沿同一条线段往返。去程的极限应力为零，回程内部则不为零。其拐点数除以 $A^2$ 趋于 $\sqrt{3\pi/8}$，因此此前的拐点数渐近下界不能再提高。尚未证明这一族没有自交。

[两个应力范围之间的间隔](SolitonClassification/Research/HighStress/StressGap.md) · [线段极限的构造](SolitonClassification/Research/HighStress/RadialWave.md)。两项均为解析研究稿。

### 最低应力可以为零时仍有哪些统一结论？

在生成元归一为 $a^2+b^2=1$、$a>0$ 时，令 $A^2=\max|S|$，$D_*=\sqrt{3\gamma}$，其中 $\gamma$ 是单位振子的平均弯曲能量密度。对任意闭合周期，当 $A\to\infty$ 时有三个可同时达到的渐近下界。

$$
  \liminf\frac{L}{A}\ge 2D_*(1+1/\gamma),\qquad
  \liminf\frac{E}{A^3}\ge \frac{4D_*}3,\qquad
  \liminf\frac{EL}{A^4}\ge8(1+\gamma).
$$

长度达到最小渐近值时，极限图形沿最大直径往返。振荡段的有效速度为 $\gamma$，回程速度为一。这里不需要事先限定转数、周期或最低应力。[半径控制](SolitonClassification/Research/HighStress/UniformRadius.md) · [极限的组成与锐界](SolitonClassification/Research/HighStress/DiameterChains.md) · [有限尺度误差](SolitonClassification/Research/HighStress/ClosedPeriodRemainders.md) · [回程偏差的 Lean 验证](SolitonClassification/Research/HighStress/ReturnRigidity.md)。这些限制仍未列尽所有可能的闭合自相似解。

### 能一边膨胀一边旋转吗？

[研究稿](SolitonClassification/Research/HighStress/RotatingExpanders.tex)给出了这样的闭曲线。转数记录沿曲线走一遍时切线转了几周。旋转系数 $b$ 则描述整条曲线随时间怎样转动。两者可以不同。新构造的解转数为零且 $b>0$，经过膨胀中心两次，有中心对称性，没有镜面对称性。对每个充分大的偶数，都能让全曲线恰有这么多个简单拐点。

缩放后，曲线的一段近乎笔直，另一段快速振荡。把两段相接的区域放大，就得到一个与具体拐点数无关的常微分方程。它的一个解决定横向偏移常数 $C_{\rm f}$。只要知道它严格为负，就能用正的旋转系数抵消这段偏移，再用连续性使位置和振荡相位同时接上。[闭合构造](SolitonClassification/Research/HighStress/RotatingRadialWave.md)

**如何省去区间积分？** 在[解析证明](SolitonClassification/Research/HighStress/FrozenSign.md)中，令 $\theta$ 为切线转角，$K$ 为辅助轨道的曲率，$E=K^2/2$。只要在负无穷远处 $\theta,K,K'$ 都趋于零，并且 $\theta$ 和 $K$ 最终为正，就能求出最初半圈的界。

$$
 \frac43\big(\cos(\theta/2)-\cos\theta\big)\le E(\theta)\le1-\cos\theta,\qquad 0<\theta\le\pi .
$$

把 $E$ 写成切线角的函数，就有 $E_{\theta\theta}+E=\sin\theta/K$。右端项虽然含有未知的曲率，仍然能比较。先从方程得到 $K\le 2\theta$，因此 $E\le\pi^2(1-\cos\theta)$。如果右端常数能取 $C\ge1$，那么与上式左右两端的显式函数各比较一次，就能把 $C$ 换成 $\sqrt C$。所以最小可用常数是 1。下界又保证切线一定在有限弧长内转到相反方向。

随后用两个微分恒等式修正横向偏移。修正量 $q$ 始终满足

$$
 q\ge(0.1+0.8/h)^2,\qquad h\longrightarrow\infty,\qquad q\longrightarrow-C_{\rm f}.
$$

[Lean 定理](SolitonClassification/SolitonClassification/IncomingSign.lean)已经证明从[负无穷远的定性条件](SolitonClassification/SolitonClassification/FrozenIncoming.lean)到 $C_{\rm f}\le-1/100$ 的整个推导，包括最初半圈和随后的所有振荡。[核验报告](SolitonClassification/Research/HighStress/IncomingSignVerification.json)记录了新增模块。从原几何问题构造出满足这些条件的极限轨道，再使实际曲线光滑闭合，目前仍用书面证明。另附的[区间计算](SolitonClassification/Research/HighStress/verify_unstable.py)只用于缩小常数范围。

### 为什么接近最短长度时只剩两族？

令 $\Lambda_*=2D_*(1+1/\gamma)$，$\omega=\sqrt{\gamma/3}$，$c_*=D_*^{1/3}C_{\rm f}$。在 $A\to\infty$ 时，前面的同一个横向偏移还决定了[长度下界的下一项](SolitonClassification/Research/HighStress/LogarithmicLength.md)。

$$
 \liminf\frac{L-\Lambda_* A}{A^{-1/3}\log A}\ge\frac{2c_*^2}{3\omega}>0.
$$

若仅有 $L/A\to\Lambda_*$，则 $\pi b A^{2/3}/4$ 与三点集 $\{0,c_*,-c_*\}$ 的距离趋于零。若更有 $L-\Lambda_* A\to0$，则[分类研究稿](SolitonClassification/Research/HighStress/NearMinimumClassification.md)给出了两族解。只数两处指定截面之间振荡段的拐点，奇数对应转数零的旋转膨胀解，偶数对应绝对转数一的镜面对称纯膨胀解。每个充分大的计数对应唯一形状，允许反射、相似变换和重新参数化。两族都达到上式的下界。

唯一性证明把两端的振荡推进到同一相位。这样就可以对闭合方程求参数导数。消去各段输入后，剩下四个实方程，其极限的雅可比矩阵可逆。这一分类和长度修正尚未完整形式化。它们与[三种形状的分类](SolitonClassification/Research/HighStress/HighStressClassification.tex)适用于不同的应力范围。一般闭曲线的全部自相似解仍待分类。

## 最低能量的非圆自相似解是哪一条？

**伯努利双扭线，而且只有这一种形状。** 设 $U=L\int k^2\,ds$，考虑光滑的平面闭合浸入自相似解。归一化弯曲能量 $U$ 不超过 $36\pi$ 时，只有一次覆盖的圆和一次覆盖的伯努利双扭线。前者的能量为 $4\pi^2$，后者恰为 $36\pi$。不需要预设曲线对称、中心恰在曲线上或旋转速度为零。

这个结论限定在自相似解中。若只要求曲线闭合且转数为零，能量最低的形状是欧拉八字形弹性曲线，能量约为 $112.44$，略低于 $36\pi\approx113.10$。两条曲线在论证中扮演不同角色。前者提供靠近最低能量时的定量估计，后者满足自相似方程。

[英文文稿的 LaTeX 源文件](SolitonClassification/Research/BernoulliComparison/LeastNoncircle.tex) · [完整证明与阅读顺序](SolitonClassification/Research/BernoulliComparison/LeastNoncircle.md) · [只保留三项的椭圆积分估计](SolitonClassification/Research/BernoulliComparison/EulerConstants.md)

这是书面解析证明，已对关键不等式和常数作交叉复核，尚未对整个定理完成 Lean 验证。[相位选择、半周期反号与中心拐点判据](SolitonClassification/Research/BernoulliComparison/AngleProfile.md)已从实际曲线验证。下文从容易单独使用的判据讲起，再说明怎样消去对称性假设。

## 什么时候必定是圆或伯努利双扭线？

设 $G=kF-5k^4/18$。如果 $G$ 在整条曲线上非正或在整条曲线上非负，那么闭合自相似解只能是圆或伯努利双扭线，允许多重覆盖。等价地，其余每一种形状都必须有一段开弧使 $G>0$，还有一段开弧使 $G<0$。这个结论没有能量、转数或对称性的限制。

**两个方向已经全部通过 Lean。** [完整解析证明](SolitonClassification/Research/BernoulliComparison/GlobalCubicComparison.md) · [曲线分类定理](SolitonClassification/SolitonClassification/BernoulliAllCubic.lean) · [核验记录](SolitonClassification/Research/BernoulliComparison/GlobalCubicComparisonVerification.json)

### 第一种情形，$G\le0$

若一个闭合自相似解处处满足

$$
kF\le\frac5{18}k^4 ,
$$

它就是伯努利双扭线的一次或多次覆盖。相似运动只有绕固定中心的膨胀，没有旋转分量。这个定理允许任意能量、转数和覆盖次数。**这一方向的证明已通过 Lean**，无需数值射击。

关键在于一段从拐点出发又返回同一点的弧。调整方向使弧内曲率为正，取 $\theta_s=k$，起始转角为零。考虑

$$
W=k_s\sin(2\theta/3)-\frac13 k^2\cos(2\theta/3).
$$

直接求导得到

$$
W_s=(k_{ss}+2k^3/9)\sin(2\theta/3).
$$

只要转角尚未达到 $3\pi/2$，右边就非正。若在弧内提前达到这个角度，$W$ 就等于 $k^2/3>0$，与 $W$ 从零开始不增矛盾。另一个方向需要用到闭合。若总转角小于 $3\pi/2$，把弧的位移投影到转角恰好过半时的切向上，前后两半的投影均严格为正，弧无法返回。因而总转角只能恰为 $3\pi/2$。这时 $W$ 首尾同为零，于是整段上 $k_{ss}+2k^3/9=0$，正是双扭线的曲率方程。

从一般自相似方程排除纯平移、消去旋转并证明存在上述返回弧，是证明中另一个关键环节。[完整推导](SolitonClassification/Research/BernoulliComparison/BernoulliComparison.md)和 [Lean 主定理](SolitonClassification/SolitonClassification/BernoulliCubicUpper.lean)均包含这一环节。
### 第二种情形，$G\ge0$

排除圆后，自相似方程会给出一个从膨胀中心出发的拐点。沿正曲率一侧记 $x=2\theta/3$，$d=F-5k^3/18$。这次上面的比较量从零开始不减。它保证曲率在 $0<x<\pi$ 内严格为正，给出可以检验的一整段弧。

证明的关键是只看这段弧的前一部分。取 $x_*=\arccos(-2/3)$，构造检验函数

$$
g(x)=\sin x\,(3\cos x+2)^2(5-2\cos x+\cos^2 x).
$$

它在 $x_*$ 有二重零点。将它和曲率、曲率导数、弹性力组合，可以构造一个量 $\Phi$，它在初始拐点等于零，在 $x_*$ 非负，沿途却不增。只要 $d>0$ 就会严格下降。因而整段上 $d=0$，初始曲率斜率的平方必须为膨胀系数的 $6/5$ 倍。常微分方程的唯一性随后确定整条双扭线。检验函数的符号只需验证一个五次多项式在固定区间内恒正。[多项式证明](SolitonClassification/SolitonClassification/BernAdjWeight.lean) · [消去曲率偏差](SolitonClassification/SolitonClassification/ArcZero.lean)

### 从中心拐点出发，如何免去数值射击？

即使 $G$ 变号，还有一条证明路线。假设曲线只膨胀，膨胀中心处有一个拐点，且 $U=L\int k^2\,ds\le36\pi$。那么曲线必为一次覆盖的伯努利双扭线。这个结论现在有[不依赖数值射击的证明](SolitonClassification/Research/BernoulliComparison/AnalyticCentered.md)。

把中心移到原点，膨胀系数归一为一。从中心走到下一个曲率零点，调整方向使中间曲率为正。若切向转角还没有超过半圈，曲线的每段位移对当前法向的投影都使 $F>0$。因此

$$
\frac{d}{ds}\left(k_s\sin\theta-\tfrac12k^2\cos\theta\right)=F\sin\theta>0.
$$

括号中的量从零开始，却在下一个曲率零点非正，产生矛盾。这说明每一端到额外零点都要消耗超过半圈的转角。由能量上界，两端之间没有这样的零点。**这一步已通过 [Lean 验证](SolitonClassification/Research/BernoulliComparison/CenteredHalfSign.md)，而且允许 $U\le16\pi^2$。**

于是可以把半条曲线上的切向转角 $\theta$ 当作自变量。令 $e=k^2/2$，撇号代表对 $\theta$ 求导，方程成为

$$
e''+e=F/k,\qquad F''+F=1/k.
$$

两个方程左边有相同的微分算子。把它们与一对显式参照函数相减，记两项误差为 $u,v$，对 $vu'-uv'$ 求导并积分。两端边界项恰好为零，配方后便能控制曲率相对误差。最后，[半弧上的收缩估计](SolitonClassification/Research/BernoulliComparison/HalfArcContraction.md)迫使总转角恰为 $3\pi/2$，曲率也随之确定。

这个方法还给出[无需能量上界的局部判据](SolitonClassification/Research/BernoulliComparison/ReturningArcWithoutEnergyCap.md)。只要一段非负曲率弧在中心的两个简单拐点之间返回，且总转角 $\Theta$ 满足 $5/12\le(\pi/\Theta)^2\le53/100$，就必为双扭线的一叶。若已知转角恰为 $3\pi/2$，则只需弧内曲率不变号、两端曲率和弹性力均为零，连两端是否重合都可以推出。[精确转角定理](SolitonClassification/Research/BernoulliComparison/ExactTurn.md)已通过 Lean。

### 一开始就允许旋转，会怎样？

**同一结论仍然成立。** 只要求 $U\le36\pi$，且相似运动的中心是曲线上的一个拐点。即使最初允许旋转，也能证明角速度必为零。于是上面的纯膨胀证明适用。这一步取代了旧证明中对 11,240 个参数矩形的逐一检验。

把中心到下一次半周期返回的弧长缩放到一。将切向角分成关于弧长中点对称和反对称的两部分，令 $p$ 为对称部分的导数。如果 $p=0$，这一叶就有镜面对称。为了证明这一点，先利用闭合条件和同能量范围内的欧拉八字形弹性曲线，限制 $p$ 的最低频率分量。再将弹性方程中关于中点反对称的部分与 $p$ 相乘并积分。假如 $p$ 不恒为零，同一个量除以 $\int p^2$ 后必须同时大于 $46$ 和不超过 $45.5$。这也排除了非零旋转速度。推导允许中途曲率变号。

[闭合条件给出的角度估计](SolitonClassification/Research/BernoulliComparison/ReturningAngleModes.md) · [排除旋转的证明](SolitonClassification/Research/BernoulliComparison/AnalyticRotation.md) · [保留的旧计算机辅助证明](SolitonClassification/Research/CenteredShooting/CenteredRotation.md)

**Lean 核验范围**　[半周期转角区间](SolitonClassification/Research/BernoulliComparison/TurnBand.md)和[回归弧的积分恒等式](SolitonClassification/Research/BernoulliComparison/RotationReturn.md)已从曲线方程推出。还验证了从指定的积分估计和傅里叶系数界得到矛盾的实数推理。对有中心拐点的情形，[从实际曲线消去旋转的定理](SolitonClassification/Research/BernoulliComparison/RotationOdd.md)还需两条谱估计。角度估计、积分比较和收缩论证尚未在 Lean 中全部接通。

### 没有中心拐点时，哪些结论仍然成立？

先考虑任意转数为零、$U\le36\pi$ 的光滑闭浸入曲线。这里不要求它是自相似解，也不需要任何对称性。

* 在唯一的横截自交点，两条有向切线的夹角 $\beta$ 满足 $1.504<\beta<1.922$ 弧度。只需对一个凸函数取两条切线，再对弧的末端积分一次。原来取网格逐段估算的步骤可以省去。[自交角与 Lean 核验](SolitonClassification/Research/BernoulliComparison/CrossingWindow.md)
* 将弧长周期缩放到二，调好起点和方向，记切向角为 $\theta$，同样归一化的欧拉八字形弹性曲线切向角为 $\psi$。那么 $|\theta-\psi|$ 在每一点都小于 $0.222$ 弧度，曲率差的均方根小于 $0.51$。[完整周期的角度估计](SolitonClassification/Research/BernoulliComparison/PeriodicAngleModes.md)

再加上自相似方程，可以利用曲线的有向面积限制不对称的程度。设 $m(t)=(\theta(t)-\theta(-t))/2$，$p=m'$。则 $p$ 在 $\sqrt2\cos(2\pi t)$ 方向上的投影长度至多为它自身均方根的 $5/8$。这个比例限制对带旋转的解也成立。[有向面积的证明](SolitonClassification/Research/BernoulliComparison/PeriodicAreaMode.md)

### 半个周期之后，曲线有什么对称性？

对上面这类零转数、$U\le36\pi$ 的自相似解，无须预设中心拐点，可以证明沿曲线走半个周期，恰好得到原曲线关于一条直线的镜像。相似运动的旋转系数为零。

这次将切向角写成 $\theta(t)=q(t)+m(t)$，其中 $q(t+1)=-q(t)$，$m(t+1)=m(t)$。有向面积限制了 $m'$ 的余弦分量，闭合条件限制了正弦分量。如果 $m'$ 仍不为零，那么把它的高频部分归一化后代入方程，同一个量一面要大于 $65$，另一面又小于 $63$。这迫使 $m$ 为零。

[Lean 已验证这两组估计如何推出矛盾](SolitonClassification/Research/BernoulliComparison/HalfShiftScalar.md)。其中一部分输入仍需从曲线的几何与傅里叶分析中导出。

[高频部分的能量下界](SolitonClassification/Research/BernoulliComparison/HalfShiftEnergy.md) · [上界和半周期镜面对称](SolitonClassification/Research/BernoulliComparison/HalfShiftSymmetry.md)

### 如何找到中心拐点？

有了半周期镜面对称，切向角的傅里叶级数里就只剩奇数频率。重新比较 $\theta(t)$ 与 $\theta(-t)$，用选定的起点消去最低频率的正弦项。如果两者仍有差异，剩余的最低频率至少是原来的三倍。将差异代入弹性方程，再次得到矛盾。这一次同一个量要同时大于 $25.6$ 和小于 $22$。

因此 $\theta(-t)=\theta(t)$。积分得到曲线通过相似中心，求导得到此处曲率为零。于是[中心拐点的证明](SolitonClassification/Research/BernoulliComparison/AnalyticCentered.md)适用。转数为正一或负一时，另一条[单圈估计](SolitonClassification/Research/LowBending/OneTurnThreshold.md)排除了非圆形状。绝对转数至少为二时，能量下界已达到 $16\pi^2$。这就覆盖了 $U\le36\pi$ 的所有转数。

[第二次反射的证明](SolitonClassification/Research/BernoulliComparison/OddFrequencyReflection.md) · [最低能量非圆解的唯一性](SolitonClassification/Research/BernoulliComparison/LeastNoncircle.md)

高于这个能量范围的自相似解仍未完全分类。

## 任意初值的长度和能量

对任意全时光滑闭浸入自由弹性流，存在与初始曲线无关的常数 $\beta>0$，使得

$$
L(t)\le C_X(1+t)^{1/2-\beta/4},\qquad
E(t)\le C_X(1+t)^{-\beta/(6-2\beta)} .
$$

这里 $C_X$ 可以依赖初始曲线。证明给出充分小的正指数存在，未计算最优值。特别地，弯曲能量趋于零。该结论不需要小能量、对称性或固定转数。**这是解析文稿的结论，Lean 已核验其中若干步骤。**

仅用 $E'=-D$ 和 $|L'|^2\le 2ED$ 就可以推出平方根上界。要进一步降低指数，需要知道曲线的哪些部分正在释放能量。向量

$$
S=\frac{k^2}{2}T+k_sN
$$

满足 $S_s=FN$。在 $F$ 很小的一段弧上，$S$ 几乎恒定，但曲率仍可能快速振荡。证明把局部弯曲能量和单位切向同时平均。平均核专门选成能消去恒定 $S$ 模型的非零谐波，随后利用齐次性让模型的一阶误差精确消失。这一步把几何近似的代价控制在实际耗散的量级。

接着在每个点选取半径 $a$，使长度为 $a$ 这一尺度上的局部加权弯曲能量乘以 $a$ 恰好等于一。用小正幂 $a^\beta$ 对能量和耗散加权，可以同时控制每个时刻的加权能量以及所有时间的加权耗散。最后在观察时间 $t$ 选取弧长尺度 $t^{1/4}$，分别估计低弯曲区域的长度与其余区域的长度，得到上述幂次。

* [平均方法与能量趋零](LengthGrowth/Research/ArclengthAveraging/BendingDecayByAveraging.md)和[长度幂次估计](LengthGrowth/Research/ArclengthAveraging/PowerBound.md)给出书面证明。
* Lean 已证明[平均半径的存在唯一性](LengthGrowth/LengthGrowth/ActualFlow/AveragingRadius.lean)、[耗散项的吸收](LengthGrowth/LengthGrowth/ActualFlow/AveragedAbsorption.lean)、[从微分估计推出长度上界](LengthGrowth/LengthGrowth/ActualFlow/AveragedFlowTransfer.lean)和[从加权能量上界推出能量衰减](LengthGrowth/LengthGrowth/ActualFlow/AveragedEnergyDecay.lean)。平均泛函的变分、其系数的局部估计与跨尺度积分仍有形式化工作。
* [四次根上界的等价条件](LengthGrowth/Research/ArclengthAveraging/CriticalScaleDissipation.md)把原问题化成一个具体问题。沿同一条流，最大绝对曲率与弯曲能量之比是否始终有正下界？

### 已完全形式化的等价条件

对每一条给定的流，长度满足四次根上界，当且仅当

$$
\sup_{t\ge0}\int\frac{k(t,s)^2}{2}a(t,s)\,ds<\infty.
$$

这个条件只需计算各时刻的几何量。正反两个方向都已经由真实曲线的方程在 Lean 中推出。[证明](LengthGrowth/Research/ArclengthAveraging/CriticalRadius.md) · [Lean 定理](LengthGrowth/LengthGrowth/ActualFlow/RadiusPacking.lean)。尚未证明每条流都满足这个条件。

### 为什么还不能取 $\beta=1$？

即使对膨胀圆，半径也满足 $R^4=R_0^4+2t$，而 $a$ 正比于 $R$，$D=\pi/(2R^5)$。所以 $\int_0^\infty aD\,dt$ 按对数发散。圆本身满足四次根长度律，却已经违反了把小正幂直接换成一所需的全时耗散界。这个例子指出了需要改动的具体步骤。

### 无需曲率导数的弦长判据

在时刻 $t\ge1$ 取弧长 $r=t^{1/4}$。沿曲线从每个起点走这段距离，比较弧长和两端直线距离。四次根增长上界等价于下式随时间一致有界。

$$
  r^{-2}\int_0^{L(t)}\left(r-|X(s+r)-X(s)|\right)\,ds .
$$

[单一尺度的证明](LengthGrowth/Research/LongChords/ChordLoss.md) · [长弦的变分估计](LengthGrowth/Research/LongChords/VariationalChords.md) · [应力上下界可比时的高频极限](LengthGrowth/Research/LongChords/MacroscopicPhase.md)。这三项是解析研究结果。长弦的估计尚不能控制同一小区域内反复绕行的曲线。

### 快速振荡时能否从极限图形恢复长度？

可以，但要有统一的尺度。考虑同一固定时间区间上一列流，取 $K_j\to\infty$，假设 $L_j/K_j$ 和 $|S_j|/K_j^2$ 在所有时间和位置都有统一的正下界和有限上界。令 $\gamma$ 为单位曲率振子的 $U^2/2$ 的周期平均。用累积相位 $a$ 表示极限曲线，写 $\widehat X_a=r\xi$，其中 $|\xi|=1$。抽取子列后，

$$
 \widehat X_t=-\frac{3\gamma}{r^2}(\xi/r)_a,\qquad
 \frac{L_j(t)}{K_j}\longrightarrow \ell(t)=\frac1\gamma\int r\,da,\qquad
 \ell'(t)=3\int |\xi_a|^2 r^{-3}\,da .
$$

在时间区间内部的任一紧子区间上，长度收敛一致，导数式几乎处处成立。细小振荡使实际长度比极限图形的长度多出一个固定倍率 $1/\gamma$。用随时间变化的空间平均半径，能在耗散可能很大的时刻也恢复这个倍率。

极限方程还有一个分类定理。允许任意随时间变化的转速、缩放率和参数变换，绕固定中心保持相似形状的光滑闭合解只有膨胀椭圆，包括圆和多重覆盖。它描述的是平均后的方程。原始曲线可以含有大量振荡，仍需单独分类。上文的旋转轮廓反例不满足这里的统一高频假设。

[相位方程与能量恒等式](LengthGrowth/Research/LongChords/PhaseCoordinates.md) · [每个内部时刻的长度恢复](LengthGrowth/Research/LongChords/LengthRecovery.md) · [极限方程的分类](LengthGrowth/Research/LongChords/PhaseEllipses.md)。Lean 已验证[耗散与时间估计](LengthGrowth/LengthGrowth/ActualFlow/MovingAverage.lean)和[从周期轮廓方程到非退化椭圆](LengthGrowth/LengthGrowth/ActualFlow/PhaseEllipse.lean)。从原始流取极限以及将任意参数的相似运动化到轮廓方程仍是解析证明。[核验记录](LengthGrowth/Research/LongChords/LengthRecoveryVerification.json)

### 允许应力消失时还能比较相位吗？

[新的相位不等式](LengthGrowth/Research/LongChords/PhaseThroughZeros.md)取消了应力的正下界。它要求适当缩放下的长度和总弯曲能量有正下界，应力和长度有上界，并有一个小应力区的加权耗散界。先把相位密度 $\sqrt v$ 换成 $\sqrt v/(1+c\sqrt v)$，再让 $c$ 趋于零。即使某些弧段在弯曲能量坐标里缩为跳跃点，极限相位仍不增。若实际时间有推进，每个固定 $c>0$ 下的截断相位都严格下降。Lean 已核验[耗散系数](LengthGrowth/LengthGrowth/ActualFlow/PhaseCap.lean)和[分弦积分](LengthGrowth/LengthGrowth/ActualFlow/PhaseSplit.lean)。极限过程与加权条件的使用见书面证明。

## 整体迁移与质心逃逸

**从一个自由流例子推广到所有正惩罚。** 把曲线改用归一化弧长 $x\in[0,1]$ 表示，令 $d\tau=L^{-4}dt$。记 $q$ 为切线角、$c$ 为竖直质心，$\Delta$ 表示与自由流在同一 $\tau$ 时的差，尖括号表示对 $x$ 取平均。用一个能量同时控制角度、长度和位置，

$$
 \mathcal E=\mu^2+(\Delta L)^2+(\Delta c)^2+\langle\Delta q\rangle^2+
 \|\Delta q_{xx}\|_2^2 .
$$

方程里最棘手的 $q_{xx}^2$ 只出现在积分中。若自由流的 $|q_{xx}|$ 有上界 $R$，那么这项的积分误差至多为 $2R\sqrt{\mathcal E}+\mathcal E$。四阶耗散使小误差满足 $\mathcal E'\le K\mathcal E$。整段时间做一次比较就能保持终点的高度余量。物理时间由每条曲线自己的时钟确定。最后做一次正比例缩放，就能选定任意惩罚系数。

[解析证明](PenalizedMigration/Research/AngleEnergy/PenaltyTransfer.md)和 [Lean 结论](PenalizedMigration/PenalizedMigration/EnergyGlobal.lean)位于独立的惩罚流项目中。能量耗散、时钟可达性和比较均已核验。形式定理仍以严格自由迁移、全局解存在及其光滑等弧长表示为输入。

**从具体初值出发的第一段。** [无附加前提的 Lean 定理](Migration/Migration/QuarterFirstPhysical.lean)已由 500 模初值恢复原始标签上的实际运动。物理时长在 $4.5\times10^{-10}$ 至 $6\times10^{-10}$ 之间。整段相对同一基点的位置误差小于 $3.2\times10^{-7}$。这个相对误差不能单独确定平移量。[首段核验说明](Migration/Research/UnforcedFlow/QuarterFirstPhysical.md)列出角度、曲率和时钟的具体界。

**另一个解析限制。** 固定正时间区间，若有大参数 $K$，使长度在 $cK$ 至 $CK$ 之间，且应力向量 $(k^2/2)T+k_sN$ 的模处处在 $cK^2$ 至 $CK^2$ 之间，则 $K$ 足够大时所有时刻的凸包共同包含一个半径至少为 $\rho K$ 的圆盘。因此这种高频情形下，任意两个时刻都不可能整体分离。[$\rho$ 的具体取值](Migration/Research/PhaseHulls/ExplicitPhaseRadius.md)来自[相位极限与共同圆盘证明](Migration/Research/PhaseHulls/StrictPhaseHulls.md)。大参数的阈值通过紧性得到。这部分是书面研究结果，尚未形式化。

**排除迁移的新条件。** 转数为 $\pm1$ 且初始 $U\le4\pi^2+12$ 时，所有时刻的凸包包含同一个正半径圆盘。取正向后，用曲率加权中心 $(2\pi)^{-1}\int X k\,ds$ 跟踪位置。与逆能量半径相比，中心移动速度最多为其增长速度的 $52\%$，每个方向的可用半径至少为该半径的 $54\%$。[证明与 Lean 范围](Migration/Research/TurnCenter/TurnCenterProjection.md)。

**多重绕行。** 写 $n$ 为转数的绝对值，$d=U-(2\pi n)^2$。下表给出的都是充分条件，满足任一行就能排除之后任意两个时刻间的整体迁移。

| 转数绝对值 | 初始余量的上限 |
| --- | --- |
| $1$ | $12$ |
| $n\ge2$ | $4n$ |
| $n\ge81$ | $8\pi+12\sqrt{1+16n^2}$ |

多重绕行时只要估计曲线宽度和切向投影的均方值，就可以控制带符号的积分。无需跟踪各拐点怎样移动。高转数时这个条件覆盖了上文精确长度定理的整个范围。[宽度论证](Migration/Research/TurnCenter/TurnWidthDisk.md) · [参数检验](Migration/Migration/TurnWidthBounds.lean) · [位移和圆盘包含](Migration/Migration/TurnWidthDisk.lean)。几何输入还没有全部接到 Lean 中的实际流。

质心逃逸已有[完整的 Lean 核验](CentroidEscape/FullVerification.txt)。原来的证明对一组具体初值做了 3,750 步核验。现在又有一条[不用数值积分的短证明](CentroidEscape/Research/Analytic/RadialCentroid.md)，对转数为一的无穷多个纯膨胀解都适用。

令 $A^2$ 是最大应力，$e$ 是在最大值处的应力方向，$Je$ 是它的正交方向。沿径向膨胀解序列，弧长质心 $\bar X$ 满足

$$
 \frac{|\bar X\cdot Je|}{A^{1/3}}\longrightarrow
             \frac{\pi D_* |c_*|}{2\omega\Lambda_*}>0 .
$$

这里的 $c_*$ 正是前面决定最短长度修正的横向偏移。把振荡段的横向高度和弧长权重分别归一化，两个极限都正比于余弦，它们的乘积积分给出 $\pi/2$。回程对质心的贡献保持有界，不会抵消增长的主项。于是可以选定一个质心偏离原点的初始形状。此后随时间膨胀，质心按同一倍数 $(1+4t)^{1/4}$ 远离原点。

[质心的独立子工程](CentroidEscape/Research/Radial/README.zh.md)从初始形状的构造一直证明到无穷多条光滑解的质心逃逸。它在固定坐标下直接积分两段一致极限，以半圆面积求出上述系数。[早期推导](CentroidEscape/CentroidEscape/AnalyticEscape.lean)保留了另一条条件式证明。

质心可以趋于无穷远，并不能直接推出整条曲线会跨过一条直线。

自由流的[整体迁移正例](Migration/Research/UnforcedFlow/CertifiedMigration.md)目前仍使用计算机辅助证明。新加入的 [Lean 拼接定理](Migration/Research/UnforcedFlow/QuarterValidation.md)说明，若四个子区间的局部误差和收缩估计成立，它们控制的是同一条真实解。[实际多项式检验](Migration/Research/UnforcedFlow/QuarterPhysicalResidual.md)把首段的逐时比较化成了方程残差与非线性差值界。四个子区间的微分残差都可由[同一个有限系数和](Migration/Research/UnforcedFlow/QuarterIntegerResidual.md)控制。独立整数程序复算得到 $40.982242<48$。Lean 已核验从这个比较到逐模误差界的推导，整数卷积本身仍由外部程序完成。[首段的非线性差值估计](Migration/Research/UnforcedFlow/QuarterMomentsActual.md)现已通过分部积分化为 13 项静态比较。其中只需将一个含 1001 个空间频率的多项式平方一次，收缩因子小于 $0.556331$。这 13 项已由 [Lean 内核直接核实](Migration/Research/UnforcedFlow/QuarterKernelMoments.md)，包含 26,598 个表项及所需平方。[新的残差估计](Migration/Research/UnforcedFlow/QuarterQuadratic.md)将剩余的高次卷积化为三项平方和与一个系数总量。[四组数据的构造](Migration/Research/UnforcedFlow/QuarterWordEnergies.md)已经在 Lean 内部完成，余项的系数总量小于 42。[平方和的提取公式](Migration/Research/UnforcedFlow/FirstEnergyDigits.md)把频率为 $n$ 和 $-n$ 的系数配对，利用一次整数平方的中间数位同时读出一整行的平方和。[第一项比较](Migration/Research/UnforcedFlow/FirstVerified.md)已由 Lean 核验，得到 $\sum_{j,n}|(V^2-U)_{j,n}|^2\le 10^{-24}$，这里的 $V$ 和 $U$ 分别是斜率多项式和它的平方近似。[第二项](Migration/Research/UnforcedFlow/SecondVerified.md)和[第三项](Migration/Research/UnforcedFlow/ThirdVerified.md)也已通过 Lean。首段总宽 $2^{-43}$，包括两个端点。每个空间频率先在这整段上取残差的上确界，再对频率求和，所得结果不超过 45。对满足初始误差条件的谱数据，[末端加权误差](Migration/Migration/VerifiedLaunch.lean)严格小于 $6\times10^{-9}$。这一步只覆盖首段四个子区间。后续时间段的误差传播和迁移终点的几何分离仍需接入 Lean。

另有[首时刻误差](Migration/Research/UnforcedFlow/RiccatiForm/FirstLaunch.md)已由具体的初始曲线推出。整个时间区间的终点分离尚未在 Lean 中证明。[正长度惩罚下的迁移](PenalizedMigration/Research/ExplicitPenalty/README.md)单列在另一项目中。
