# 从弯曲能量到光滑收敛

[任意阶能量界](../../LengthGrowth/Smoothing/BarrierControl.lean) · [曲率判据](../../LengthGrowth/Smoothing/Upgrade.lean) · [曲线判据](../../LengthGrowth/Smoothing/FrenetLimit.lean) · [核验记录](verification.json) · [长度专题](../../../Topics.zh.md#长度增长)

设 $X$ 是给定的光滑全时闭浸入曲线，满足自由弹性流的纯法向方程。令 $x=s/L(t)$ 为单位区间上的归一化弧长，记

$$
K_t(x)=L(t)k_t(L(t)x),\qquad A_j(t)=\int_0^1|\partial_x^j K_t|^2\,dx .
$$

这里 $k$ 是有符号曲率，$A_0=U=L\int k^2\,ds$。下述结论对转数、对称性和自交没有限制。

## 三个结论

1. 若 $U$ 最终有界，则存在共同起始时间 $a>0$，每个 $j\ge0$ 都有 $M_j<\infty$ 使 $A_j(t)\le M_j$ 对所有 $t\ge a$ 成立。由一维估计，各阶导数也一致有界。$M_j$ 可以依赖给定的演化。
2. 设比较曲率 $P_t$ 在单位区间上光滑，各阶导数的端点值相等，各阶平方积分最终有界。若 $\int_0^1|K_t-P_t|^2\,dx\to0$，则每个 $j$ 都有 $\partial_x^j(K_t-P_t)\to0$ 一致成立。这个假设本身已保证 $U$ 最终有界。
3. 对应的两条单位速曲线若位置和切向已一致接近，则所有阶的曲线导数也一致接近。比较曲线的相位可以逐时刻选取，证明无需求它的时间导数。

以上是对实际演化的估计。使用第二、三条时，仍须为具体的极限形状证明低阶收敛。它们本身不判定哪条曲线会成为极限。

## 最高阶项为什么能控制余项

记 $F=k_{ss}+k^3/2$，$D=\partial_s$。在原来的材料坐标下，令

$$
R_j=\partial_t D^j k+D^{j+4}k .
$$

[演化公式](../../LengthGrowth/Smoothing/JetEvolution.lean)把全部低阶项写成一个递推

$$
R_0=-D^2(k^3/2)-k^2F,\qquad R_{j+1}=D R_j-kF D^{j+1} k.
$$

对 $m\ge1$，在任一时刻记 $H^{4(m+2)}=1+A_{m+2}$，$B\ge\max(1,U)$。周期分部积分给出 $A_{j+1}^2\le A_j A_{j+2}$。[离散插值](../../LengthGrowth/Smoothing/Interpolation.lean)和[点态估计](../../LengthGrowth/Smoothing/Pointwise.lean)于是给出

$$
A_j\le B H^{4j}\quad (j\le m+2),\qquad
|\partial_x^jK|\le 2B H^{2j+1}\quad(j<m+2).
$$

令 $W=L^4 kF$，$P=L^{m+4}R_{m-1}$，均改写到单位区间上。先对含 $D R_{m-1}$ 的一项分部积分，[精确恒等式](../../LengthGrowth/Smoothing/EnergyBalance.lean)为

$$
\begin{aligned}
L^4 A_m'={}&-2A_{m+2}-2\int_0^1(\partial_x^{m+1} K)P\,dx\\
&-\int_0^1 W(\partial_x^m K)^2\,dx
+(2m+1)A_m\int_0^1 W\,dx .
\end{aligned}
$$

[多项式的求导规则](../../LengthGrowth/Smoothing/Forms.lean)同时记录长度缩放次数、$H$ 的指数上界和最高导数阶数。因此 $W=O(H^6)$，$P=O(H^{2m+5})$。在第一项积分里对 $\partial_x^{m+1}K$ 使用平方积分界，右侧除最高阶耗散外的三项合计至多 $C(m,B)H^{4m+7}$。最高阶耗散的幂次为 $4m+8$。

[吸收估计](../../LengthGrowth/Smoothing/Absorption.lean)给出只依赖于 $m,B$ 的门槛。超过门槛时 $L^4 A_m'\le -A_{m+2}$。随后用中值定理排除从下方穿越门槛，得到第一条结论。

## 从积分误差到所有阶

对差 $K_t-P_t$ 再作一次同样的周期分部积分。各阶平方积分有界且零阶趋于零，逐阶使用对数凸性即得每阶平方积分趋于零。一维振荡估计将此提升为一致收敛。最后通过 [Frenet 递推](../../LengthGrowth/Smoothing/FrenetForms.lean)将曲率收敛传给单位切向及曲线本身。

## 复核

在仓库的 LengthGrowth 项目下运行下列命令。

~~~sh
lake build LengthGrowth.Smoothing.SmoothingAudit
~~~

20 个新增模块均已无警告通过 Lean 4.33.1 编译。含依赖共 183 个模块，已有依赖按源码、编译对象与直接依赖的 SHA-256 核对后复用。[公理检查](../../LengthGrowth/Smoothing/SmoothingAudit.lean)覆盖 298 个声明，其中 183 个为定理，仅允许 propext、Classical.choice 和 Quot.sound。
