# 双扭线为什么越绕越慢

把一条伯努利双扭线沿同一图形绕行 $M$ 次。所有圈一起转一个小角度，曲线只改变了朝向。相邻圈的转角略有差异时，这种差异会衰减。这个项目给出最慢线性衰减率的精确首项，适用于任意正整数 $M$，无须给扰动加对称条件。

[最终定理](LemniscateSpectrum/Theorem.lean) · [英文证明](LemniscateSpectrum.tex) · [核验记录](verification.json) · [复核办法](README.md)

## 结论

在归一化时间下，记周期 $H^4$ 定义域上的法向线性化算子为 $A_M$，底空间取复 $L^2$。把零以外的谱到虚轴的距离记作 $g(M)$。

* 零特征空间恰为整体旋转方向，且不存在长度为二的广义特征向量链。实部大于 $-1/4$ 的所有谱点都是实特征值，在这个范围内也不存在这种链。
* 存在与覆盖次数无关的 $c>0$，使 $g(M)\ge c/M^2$。进一步有

$$
\lim_{M\to\infty} M^2 g(M)=\pi^2 D,\qquad D=\frac{R(1)}{S_*(1,0)}>0 .
$$

* 对充分大的 $M$，决定谱隙的正是平移半个周期后相位变为 $e^{\pm i\pi/M}$ 的两个方向。这里的“充分大”没有给出数值阈值。

原证明已有 $M^{-2}$ 的上下阶估计。这里增加了极限常数、最慢相位和谱边缘实性。常数 $D$ 由一个固定区间上的常微分方程精确定义，无需先知道它的小数值。原稿的单圈下界 $5$ 和多圈下界 $1/(2M^2)$ 仍由[原项目](../../Lemniscate.lean)支持。新项目只处理谱定理，非线性收敛的结论和参数范围请看原稿。

## 最关键的化简

### 只留一个端点条件

取 $q''=-q^3$，从 $q(0)=1, q'(0)=0$ 开始，记首次到达 $-1$ 的时间为 $P$。线性化后的系数只依赖 $u=q^2$ 和 $u'$，所以一个周期只需走 $P$。对给定单位复数 $\zeta$，先让函数、一阶和三阶导数在两端按 $\zeta$ 匹配。用起点斜率等于 $1$ 固定大小，二阶导数还差一个数

$$
\delta(\lambda,\zeta)=\overline\zeta X_{\lambda}''(P)-X_{\lambda}''(0).
$$

它等于零就得到了特征函数。能这样做的原因是，在起点斜率为零的子空间上，二次型有严格负上界 $-7/2$。对一般斜率，上界变成 $3$ 加一个边界项。两条估计都来自配方。用到的三个多项式组最高只有三次，展开后的行列式最高十六次。英文稿第 5、6 节给出所有系数和正性检验。

### 为什么恰好是二次

旋转给出一个已知的零模。扣去它后，剩余解带一个因子 $\zeta-1$。另一个因子来自二阶方程

$$
y''+\tfrac{21}{16}u y=0.
$$

把它的两个独立解两两相乘得到三条守恒律。中间一条给出第二个因子，另外两条排除系数为零。结果是整个单位圆上的精确恒等式

$$
\delta(0,\zeta)=|\zeta-1|^2 R(\zeta).
$$

只要在 $\zeta=-1$ 判断一次符号，就知道 $R$ 处处严格为正。再解一次带右端项的方程，得到 $\delta(x,\zeta)=|\zeta-1|^2 R(\zeta)+xS_*(\zeta,x)$。两条二次型估计给出 $S_*(1,0)>0$。这就解释了为什么零点不会比二次更平坦。

### 为什么每个覆盖次数都包含在内

对 $2M$ 次平移取有限和，就能分离所有相位。离 $1$ 最近的非平凡相位与 $1$ 的弦长为 $2\sin(\pi/(2M))$。平方后乘 $M^2$ 趋向 $\pi^2$。连续性和紧性排除了远处相位在大覆盖时抢先达到谱隙的可能。

## 可以怎样检查

| 要核对的事情 | 文件 |
| --- | --- |
| 标准双扭线、标架、驻定性、法向图的逐点一阶变分 | [几何](LemniscateSpectrum/Geometry.lean) · [变分](LemniscateSpectrum/Variation.lean) |
| 三组多项式、边界项和两次比较 | [配方](LemniscateSpectrum/Multipliers.lean) · [能量](LemniscateSpectrum/Energy.lean) · [比较](LemniscateSpectrum/Comparison.lean) · [四分之一周期](LemniscateSpectrum/Quarter.lean) |
| 二阶方程、守恒律和正系数 | [二阶方程](LemniscateSpectrum/Hill.lean) · [守恒律](LemniscateSpectrum/Invariants.lean) · [边界值](LemniscateSpectrum/Boundary.lean) · [谱带](LemniscateSpectrum/Band.lean) |
| 线性系统、周期定义域、存在有界逆的充要条件 | [线性系统](LemniscateSpectrum/LinearSystems.lean) · [边值问题](LemniscateSpectrum/Evolution.lean) · [积分](LemniscateSpectrum/Integral.lean) · [有界逆](LemniscateSpectrum/Inverse.lean) · [定义域](LemniscateSpectrum/Domain.lean) |
| 覆盖、零空间、最近相位与渐近极限 | [有限和](LemniscateSpectrum/Cyclic.lean) · [零模](LemniscateSpectrum/Neutral.lean) · [极限](LemniscateSpectrum/Asymptotic.lean) · [全谱](LemniscateSpectrum/Algebraic.lean) |

这 20 个证明模块另有一个[公理检查文件](LemniscateSpectrum/AxiomAudit.lean)和一个[总入口](LemniscateSpectrum.lean)。独立编译时对项目命名空间的 1,270 个声明逐一追溯公理，全部只依赖 Lean 的标准公理。不读取双扭线旧项目的谱表，也不使用 `native_decide`。四阶周期空间采用一维积分表示，三阶导数等于常数加上某个 $L^2$ 函数的原函数。
