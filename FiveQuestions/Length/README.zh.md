# 长度增长的局部原因与临界尺度上的正负曲率

**先累计变号点。** 用 $Z$ 记一圈曲率实际变号的次数，取 $\tau=\tfrac14\log(1+2t)$。只要
$$
       \int_0^T Z^{13/9}\,d\tau=O(1+T),
$$
就有 $L(t)=O(t^{1/4}\log t)$。更弱的[时间平均条件](TimeAverage.zh.md)先在每个单位时间段累计次数。长期累积用 $10/7$ 次方，[从转角恢复长度](Exponential.zh.md)只在邻近时间用 $43/30$ 次方和一个对数因子。两者都低于[瞬时导数的尖锐幂次](Packets.zh.md) $3/2$。若每个单位时间段的累计次数一致有界，则全部曲率零点数按重数计也一致有界。

**只在出现零应力点时检查曲线。** 写 $P=\sqrt U,\ r=L/P$。把长度为 $r$ 的窗口沿曲线滑动，用实值切角的增量，置
$$
 W=P-\frac1r\int_0^L|\theta(s+r)-\theta(s)|\,ds .
$$
若变号点数无界，对每个充分大的整数 $K$，都存在一次[越过阈值的时刻](Entries.zh.md)，当时有 $k=k_s=0$ 的点，且 $W\ge c K^{9/16},\ U\ge c^2 K^{9/8}$。特别地，只在出现零应力点的时刻控制 $W$，就等价于所有曲率零点的总数有界。[幂次计数](PowerZeros.zh.md)的证明依次使用[局部能量和解析半径](LocalZeros.zh.md)、[材料时间圆盘](TimeDisk.zh.md)与[沿弧延拓](Sideways.zh.md)。最后一步在曲率极小处按长弧计数。

**零点、长度和圆周。** [零点等价定理](Defect.zh.md)表明，若在每个单位对数时间段内，正负曲率的混合区域满足文中的积分界，则所有曲率零点的总数一致有界，允许按重数计。反之也成立。这时[实际长度的增长公式](CircleLaw.zh.md)只需累加每个变号拐点的切线角速度，任意两个晚期时刻之间的误差一致有界。若 $L/(1+2t)^{1/4}$ 趋于无穷，按弧长读出的位置和有向切线在单位圆上均匀分布，顺、逆时针各占一半。这个几何结论适用于满足等价条件的所有流，包含原来的任意转数例子。

**从长时间轨道反推开曲线。** 假设充分晚时每圈至多 $Z$ 个真实变号点。若沿某列时间 $q(\tau)/\tau\to c>0$，则[必有两端反向的开曲线](Fronts.zh.md)，它能反复回到任意接近自身的形状，平均转速的绝对值至少为 $c/(2Z)$。这是对原来的旋转开剖面构造所作的反向研究。

**什么样的耗散能控制整条曲线。** 在长度为 $r^4$ 的任意时间段 $I$ 上，[全长估计](Average.zh.md)给出
$$
 \max_I L\le C\left(L(\min I)+
           \iint_I\frac{F^2}{\sqrt{r^{-4}+R^2}}\,ds\,dt\right),
$$
其中 $R$ 为应力大小。统一常数下不能将权重换成高应力处的 $o(1/R)$，即使只考虑转数一的嵌入图形。达到这一量级的是[前两段能谱](../Bands/README.zh.md)中的小周期嵌入解。把 $I$ 取为相邻的时间加倍区间，[终时检验](Terminal.zh.md)只需上式的积分为 $O(r\log r)$。原项目任意转数的例子恰好达到这个阶，并可从耗散读出对数系数。对所有解的统一时间阶数仍待证明。

**一个积分同时读取三种运动。** [应力积分](Charge.zh.md)给出任意有限时间段的长度估计。只需控制式 (4) 中一个带符号的累积量，即得普遍对数上界，目前没有证明它对所有轨道成立。[带权穿越估计](WeightedTravel.zh.md)说明高应力区的速度平方只需按应力的负四分之三次幂计入。[闭合解与两端剖面](ChargeProfiles.zh.md)给出这个积分的两个准确公式。对所有闭合自相似解，它只数曲率零点。对原项目的开剖面，端点差直接恢复对数长度的系数。对相应的实际闭合演化，式 (4) 左侧有界。

**从一般流到椭圆和直径。** [简谐运动极限](Oscillator.zh.md)从闭合自相似解与光滑相位流中出现的同一个量出发，给出一般流的半径上界。先取初始能量乘积趋于无穷，再让归一化时间趋于无穷，位置平方和应力共用上界 $2/\pi$。在极限中，若这个量的最大值在一段十六倍时间内几乎不下降且远离零，就可以提取一条完整的椭圆或直径。所用相位至少为半个振子周期的积分。

**曲线能走到哪里。** [空球定理](EmptyBall.zh.md)在任何能量下控制到初始像集本身的距离。[应力和位置比较](Pressure.zh.md)给出高能极限中统一控制应力和位置的标量不等式。它只要求初始切片损失率有界，可以用来分别约束向外伸出凸包的弧、进入空洞的弧和相对于任意中心的平方和。[几何推论](Reach.zh.md)还给出不限制初始损失的四次根位移比较。它在任意固定的归一化时间段上有一个随初始能量乘积趋于无穷而消失的误差。

**原曲线进入新区域的代价。** [半平面局部估计](Travel.zh.md)和[直线两侧的往返](Crossings.zh.md)适用于任意时间段。设经过时间为 $h$、弯曲能损失为 $D$、终时总绝对曲率为 $B$。新伸出初始凸包的距离至多 $C(hD)^{1/3}$，原曲线净增的长度至多 $C(hD B^2)^{1/3}$。证明只在原曲线上积分，自动处理应力零点和重复绕行。第一项的量级由[无镜面过渡解](../Transition/README.zh.md)达到。第二项仍需控制小折返才能得到普遍的对数上界。

**实际曲线上的新比较。** [只限制初态的应力和能量估计](FreePeak.zh.md)允许以后的长度任意大。起始能量乘积 $L_0E_0$ 趋于无穷时，按 $T=tE_0/L_0^3$ 计时。以 $H$ 表示全曲线最大应力乘 $L_0/E_0$，则每个固定 $\delta>0$ 都有
$$
         \int_\delta^\infty
                   (H-1/(\pi\sqrt{3\gamma T}))_+^3\,dT=o(1).
$$
这里的时间积分可以截到任意存在终点。[有序取样](OrderedSamples.zh.md)和[小应力处的双尺度估计](SmallStress.zh.md)处理应力零点及能量瞬时损失。[比较应力](WeakPeak.zh.md)和[比较弯曲能](DiameterMass.zh.md)使用同一条直径。在相位上任选给定质量，弯曲能最多等于直径上靠近中心的一段所携带的能量。最后一句是高频极限命题，有限频率的准确条件见[原曲线版本](FreePeak.zh.md)。

**有效流的形状。** [平方和的热方程](Heat.zh.md)把高应力自相似图形的椭圆与一般相位流联系起来。在正应力相位方程上，位置的四次根上界不需要应力比的限制。自然尺度应力有统一正下界时，未来极限是一张固定的椭圆。[弱解正则性与转向](Regularity.zh.md)给出另一种由时间段平均量控制总长度的判据。

[初始长度和弯曲能](Bending.zh.md)给出了不需要应力或拐点条件的高能衰减估计。证明把[原项目的多尺度估计与高频相位合在一起](Torus.zh.md)。该估计控制能量减半所需的时间，尚未控制半衰期内长度增加的总量。

[转角判据](Angular.zh.md)给出另一种估计。它只统计两侧都转过超过 $11/5$ 弧度的简单拐点，还能区分连续接近半圈的转弯。[例子](Packets.zh.md)给出相应的最坏瞬时阶数。

本文给出一个无条件的局部耗散不等式，以及由它得到的条件性最优增长定理。它把问题压缩到一项具体的时空积分。本文没有假设曲率零点个数有限，也没有证明该时空积分对每一条流都满足所需上界。

## 1　两个归一化共用的空间估计

设 $u$ 为任意实值光滑周期函数，周期 $q>0$，记

$$
 w=2u''+u^3,\quad
 d=(|u|-1)^2,\quad e=(w-u)^2,\quad
 A_\pm(x,r)=\frac1{2r}\int_{x-r}^{x+r}u_\pm^2,\quad
 m_r(x)=\min\{A_+(x,r),A_-(x,r)\}.
$$

其中 $u_\pm=\max(\pm u,0)$，短圆上的区间按周期延拓积分。无区间说明的积分取一个周期。存在绝对常数 $a\ge1,\ \eta>0,\ c>0,\ C<\infty$ 使下列两个估计同时成立。设

$$
 \mathcal M(u)=\int_{\{m_a>\eta\}}m_a(x)\,dx .
$$

则

$$
\begin{aligned}
 \int (w^2-uw-u^2+1)&\ge c\int(d+e)-C\mathcal M(u),\\
 \int (w^2-3u^2+2)&\ge c\int(d+e)-C\mathcal M(u). \tag{1}
\end{aligned}
$$

$\mathcal M$ 只计入一个定长窗口内正曲率、负曲率两者都达到阈值的部分，权重取两者积分中较小的一个。相邻的很多拐点不一定对应很多费用。整段单向转弯无论有多少次曲率振荡，费用均为零。

### 第一环节　强应力强迫两种符号同时出现

令 $r=(u^4+4u'^2)^{1/2}$。把它当作向量 $(u^2,2u')$ 的长度，得到 $|r'|\le |w|$ 几乎处处。在 $r>0$ 处用 $r'=2u'w/r$，零集则由绝对连续性处理。另有

$$
 (2uu')'=(r^2-3u^4)/2+uw,\qquad 2u''=w-u^3. \tag{2}
$$

固定长度 $b\ge1$ 的区间 $I$，用 $\langle\cdot\rangle$ 表示其平均，$H=\max_I r,\ B=\langle w^2\rangle$。存在依赖 $b$ 的 $C_b$，使得

$$
 H>C_b(1+\sqrt B)\quad\Longrightarrow\quad
 \min(\langle u_+^2\rangle,\langle u_-^2\rangle)\ge H/100 . \tag{3}
$$

若否，可令 $H\to\infty,\ \sqrt B=o(H)$。由于 $\operatorname{osc}_I r\le b\sqrt B$，有 $r/H\to1$ 一致成立。在 (2) 第一式中端点项为 $O_b(H^{3/2})$，$\langle|uw|\rangle\le\sqrt{HB}$，故 $\langle u^4\rangle/H^2\to1/3$。因 $|u|\le\sqrt H$，$\langle |u|^3\rangle\ge(1/3-o(1))H^{3/2}$。第二式却给出 $|\langle u^3\rangle|\le\sqrt B+2H/b=o(H^{3/2})$。所以两种符号的三阶矩都至少为 $(1/6-o(1))H^{3/2}$，再除以 $\sqrt H$ 即矛盾。

### 第二环节　每个中心只选一个检验值

取非负光滑偶函数 $\chi$，支撑在 $[-1,1]$，积分为 $1$。记 $\chi_R(h)=\chi(h/R)/R$，$R\ge1$ 稍后选定。以下 $A,B,D,Z$ 表示在 $[x-R,x+R]$ 上 $u^2,w^2,d,e$ 的平均。取大常数 $K\ge4$。对每个窗口中心 $x$ 作如下选择。

* 若 $B>K(1+A)$，置 $\sigma(x)=0$。此时 $1+A\le4 Z/K$，因为 $B\le2Z+2A$。
* 其余窗口若 $m_R>\delta$，也置 $\sigma(x)=0$。
* 剩下的窗口按 $A_+\ge A_-$ 或 $A_+< A_-$ 分别选 $\sigma(x)=1$ 或 $-1$。

在第二类窗口，$A\le C_{R,K,\delta} m_R$。事实上若 $H$ 很大，$B\le K(1+A)\le K(1+H)$，(3) 适用。若 $H$ 有界，则用 $m_R>\delta$。在第三类窗口，只要 $\delta\le1$，同理得 $H$ 一致有界，界只依赖 $R,K$。于是 $|u'|\le H/2$ 一致有界。选充分小的固定 $\delta>0$，整段便有 $\sigma(x)u\ge-1/4$。否则从某点开始至少有一段统一正长度的区间满足 $\sigma(x)u\le-1/8$，与次要符号的平方平均不超过 $\delta$ 矛盾。

### 第三环节　配方

分别记 (1) 左侧的两个被积函数为 $P_1,P_2$。若 $\sigma=\pm1$，直接计算得到

$$
\begin{aligned}
 P_1&=(w-(u+\sigma)/2)^2+(\sigma u-1)^2(\sigma u+3/4)+2\sigma u'',\\
 P_2&=(w-\sigma)^2+(\sigma u-1)^2(2\sigma u+1)+4\sigma u'' .
\end{aligned}
$$

在第三类窗口，除去最后一项后，两式均至少为 $(d+e)/8$。当 $\sigma=0$ 时，两式都至少为 $(d+e)/8-4u^2$，由 $d\le1+u^2,\ e\le2w^2+2u^2$ 以及 $uw\le (u^2+w^2)/2$ 可见。

对点 $y$ 用以 $x$ 为中心的核 $\chi_R(y-x)$ 加权，再对 $x$ 积分。令 $g=\chi_R*\sigma$。二阶导数项成为 $2\int u g''$ 或 $4\int u g''$。由 $\chi_R\le\|\chi\|_\infty/R$ 和 $m_{2R}\ge m_R/2$，前两类窗口的损失之和至多

$$
 \frac{C_\chi}{K}\int e
 +C_{R,K,\delta,\chi}\int_{\{m_{2R}>\delta/2\}}m_{2R}. \tag{4}
$$

### 第四环节　为什么检验值变化不会产生长度正比的误差

在 $g''(y)\ne0$ 处，距 $y$ 不超过 $R$ 的窗口中心上 $\sigma$ 不可能几乎处处为同一常数。将下标 $2R$ 用于以 $y$ 为中心、半径 $2R$ 的平均。若附近有第一类窗口，则 $Z_{2R}\ge K/8$。若有第二类，则 $m_{2R}>\delta/2$。否则有两个中心选择了相反符号。若其中之一 $A<1/4$，由 Jensen 不等式 $D_{2R}\ge1/8$。若两者 $A\ge1/4$，则 $m_{2R}\ge1/16$。故取 $\eta=\min(\delta/2,1/32)$ 时

$$
 {\bf1}_{g''\ne0}\le
 8D_{2R}+8Z_{2R}/K+\eta^{-1}m_{2R}{\bf1}_{m_{2R}>\eta}.
$$

又有 $|u|\le d+2$ 和 $|g''|\le\|\chi''\|_1/R^2$。因此二阶导数项的绝对值至多

$$
 \frac{4\|\chi''\|_1}{R^2}
 \left(17\int d+\frac{16}{K}\int e+
             \frac2\eta\int_{\{m_{2R}>\eta\}}m_{2R}\right).
$$

先选 $R$ 大，再选 $K$ 大，最后选 $\delta$ 小，前两项和 (4) 的第一项可以同时吸收。取 $a=2R$ 即得 (1)。

## 2　直接应用于物理时间

设 $X_t=-FN,\ F=k_{ss}+k^3/2$，$L$ 为长度，$E=\frac12\int k^2ds$。取 $r(t)=(1+2t)^{1/4}$，$\tau=\log r$，$dx=ds/r$，$u=r k,\ w=2 r^3 F$，此时周期为 $q=L/r$。令

$$
 \mathcal H=L/r+2rE=\int(1+u^2)\,dx.
$$

由 $L_t=\int kF,\ E_t=-\int F^2$ 直接得到

$$
 \frac{d\mathcal H}{d\tau}=-\int (w^2-uw-u^2+1)\,dx .
$$

所以每条闭合光滑解都满足

$$
 \mathcal H(T)+c\int_0^T\!\!\int(d+e)\,dx\,d\tau
 \le\mathcal H(0)+C\int_0^T\mathcal M(u(\tau))\,d\tau . \tag{5}
$$

**推论**　若 $\int_0^T\mathcal M(u)\,d\tau=O(1+T)$，则
$L(t)=O((1+t)^{1/4}\log(2+t))$，且 $E(t)=O((1+t)^{-1/4}\log(2+t))$。若右端的累积量有界，两项都可去掉对数。反过来，任何超过对数上界的单条轨道都必须有一列时间使上述混合量的时间平均趋向无穷。这个必要条件只涉及当时的曲率分布，不涉及高阶导数或零点重数。

## 3　均方根尺度，临界频谱的线性误差

现改取 $\lambda=\sqrt{2E/L},\ q=\lambda L,\ dx=\lambda ds,\ u=k/\lambda,\ w=2F/\lambda^3$。有 $\int u^2=q$。记
$\mathcal B=q^{-1}\int w^2,\ \mathcal A=q^{-1}\int uw$。第二条空间估计给出

$$
 1-\sqrt{\mathcal B}\le C\mathcal M(u)/q. \tag{6}
$$

当 $\mathcal B\ge1$ 时显然，其余情形直接用 $1-\sqrt{\mathcal B}\le 1-\mathcal B$。

而 $m_a(x)$ 不超过窗口内 $u$ 的方差。事实上若均值非负，则负半轴上 $(u-\bar u)^2\ge u_-^2$，均值非正时同理。用两两差的平方表示方差，得到

$$
 \mathcal M(u)\le\frac1{8a^2}\int_{-a}^{a}\int_{-a}^{a}
        \int_0^q |u(x+y)-u(x+z)|^2\,dx\,dy\,dz . \tag{7}
$$

只需要有界距离上的平方增量。取 $\widehat u_n=q^{-1}\int_0^q u(x)e^{-2\pi i nx/q}dx$，
$H=\sum |n|\,|\widehat u_n|^2$。由 Parseval 及 $|e^{i\alpha}-1|^2\le4|\alpha|$ 可知 (7) 右端不超过 $C_a H$。因而

$$
 1-\sqrt{\mathcal B}\le C H/q.
$$

这把[原先的 $2/3$ 次幂误差](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/Research/CriticalCurvatureSpectrum/ForceAtTheRMSFrequency.md)改为一次。此处 $w$ 是该文记号的两倍。(7) 还允许 $H$ 无界。例如一段长的正平台和一段长的负平台只在固定宽度内过渡，则 (7) 有界。

对任意 $0\le\alpha<1$，若仅在 $q$ 足够大且 $q'>0$ 的切片上有 $\mathcal M\le C_0 q^\alpha$，则

$$
 L(t)=O\left((1+t)^{1/4}(1+\log(2+t))^{1/(1-\alpha)}\right),\qquad E(t)\to0. \tag{8}
$$

证明如下。令 $\xi=\log(E(0)/E)$，由能量与长度演化式得

$$
 \frac{d\log q}{d\xi}=\frac{\mathcal A-\mathcal B}{2\mathcal B}
 \le\frac{1-\sqrt{\mathcal B}}{2\sqrt{\mathcal B}} .
$$

在给定切片上由 (6) 得 $\sqrt{\mathcal B}\ge1/2$，故 $d(q^{1-\alpha})/d\xi\le C$。对每段越过阈值的时间区间积分，下降部分可直接保留。于是 $q^{1-\alpha}\le C(1+\xi)$。若 $E$ 有正的极限，则 $L$ 有界，然而分部积分给出 $E=-\int (X-X_0)\cdot N\, F\,ds$，取 $X_0$ 在曲线上便有 $E^2\le L^3\int F^2/4$，矛盾。

若 $L(t)>2L(0)$，取 $L(s)=L(t)/2$ 的最后时刻。由 $L_t^2\le2E(-E_t)$，有
$L(t)/2\le\sqrt t E(s)=\sqrt t q(s)^2/L(t)$。又由闭合曲线总绝对转角至少为 $2\pi$，有 $\xi(s)\le C+\log L(t)$。利用 $L(t)\le L(0)+\sqrt t E(0)$ 即得 (8)。

## 4　混合窗口占用的长度

仍在第 3 节的尺度上。令 $J=|\{x:m_a(x)>\eta\}|$。还有仅看这部分占用长度的版本

$$
 \int(w^2-1)\ge c'\int(d+e)-C'(J+J^3). \tag{9}
$$

设 $D=\int e$。若 $J=q$，则 $\mathcal M\le q=J$。实际闭曲线恒有 $q\ge2\pi$，下文针对这个范围。

设 $J<q$。对任意 $y$ 属于某个混合窗口，存在离它至多 $J+a$ 的中心 $x$ 满足 $m_a(x)\le\eta$。这是因为任一连通分量长度至多 $J$。由 (3)，在此中心的窗口有
$H\le100\eta+C_a(1+\sqrt B)$，又 $B\le2Z+2H$。利用 $q\ge2\pi$ 控制重复积分的次数，有 $r(x)\le C_a(1+\sqrt D)$。沿连接 $x,y$ 的一条短弧，长度 $l\le J+a$，记 $S$ 为弧上 $r$ 的最大值。由 $|r'|\le|w|\le |w-u|+\sqrt r$，

$$
 S\le C_a(1+\sqrt D)+\sqrt{l D}+l\sqrt S .
$$

故 $u(y)^2\le C_a(1+J^2+\sqrt{(1+J)D})$。在所有混合中心积分并用 Young 不等式得，对每个 $\varepsilon>0$，

$$
 \mathcal M\le C_{\varepsilon,a}(J+J^3)+\varepsilon D .
$$

代入 (1) 第二式并吸收即证 (9)。这说明混合区总长度有界就足以推出对数上界。这里完全允许混合区内的曲率幅值、变化次数和导数没有先验上界。

## 结论的范围

[已有闭合流](https://github.com/qumiha151-wq/lemniscate-stability-lean/tree/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/Research/SixFlow)达到 $t^{1/4}\log t$ 的量级，给出了普遍估计所能达到的下限。本文说明，若存在增长更快的闭合流，那么在第 2 节的尺度，混合量的对数时间平均无界。同时在第 3 节的尺度，必须在乘积上升且乘积任意大的切片上出现总长度无界的混合区域。(1) 至 (9) 均为解析推导，尚未证明任意轨道能排除上述情况，也本页的窗口积分论证尚未作 Lean 验证。[其余各篇的 Lean 核验清单](Lean/README.md)列出已验证的具体步骤。
