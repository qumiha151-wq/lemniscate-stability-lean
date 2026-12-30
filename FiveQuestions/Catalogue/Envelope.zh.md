# 从局部椭圆到完整的高应力图像

[最小应力占比趋零时的补充分类](Star.zh.md) · [不变圆盘的构造](Disks.zh.md) · [能量与拐点的精确渐近范围](EnergyWindow.zh.md) · [固定转数的分类](../Mirror/README.zh.md) · [无界转数的无镜面例子](../Mirror/Unbounded.zh.md)

高应力下，曲线的一小段接近椭圆的一小段。走完全部周期后，问题变成许多段椭圆如何组合。先证明一个约束。无论曲线绕多少圈，沿途看到的椭圆两条半轴的平方和始终近似相等，误差不随周期增加。此后只需跟踪轴比和长轴方向。

## 1　全局结论

取闭合平面自由弹性流相似解，中心在零，生成元 $a+ib$ 满足 $a^2+b^2=1,\ a>0$。取左法向 $N_{\rm l}=iT$，应力 $S=(k^2/2)T+k_sN_{\rm l}$。考虑
$$
    A^2=\max|S|\to\infty,\qquad \min|S|\ge\delta A^2,\qquad
    0<\delta<1\text{ 固定}.
$$
允许重复覆盖，转数、支撑周期数、能量均没有上界。记
$$
    U_0''=-U_0^3/2,\quad U_0(0)=\sqrt2,\quad U_0'(0)=0,\qquad
    P=\text{最小正周期},\quad
    \gamma=\overline{U_0^2/2},\quad c=3\gamma,\quad \omega=\sqrt{\gamma/3}.
$$
把平面坐标除以 $A\sqrt c$，记 $Z=X/(A\sqrt c)$，定义 $w=|S|/A^2$。

**定理一。** 在整个闭合周期上
$$
             \operatorname{osc}\big(w+|Z|^2\big)\le C_\delta A^{-2}.     \tag{1}
$$
设一个完整遍历有 $2M$ 个拐点，转数绝对值为 $N$。$A$ 充分大时 $N>0$，且
$$
       \frac{\omega P}{\pi}\frac{M}{N A^2}
           =1+\min w+O_\delta(A^{-2}).                                \tag{2}
$$
因此只从应力极值和拐点个数就能恢复转数的主项。以上误差常数对所有周期相同。

**定理二。** 取子列使 $\min w\to t_0^2$。设 $t_*$ 为[选定的椭圆轴比](../Mirror/README.zh.md)（约 $0.38035$）。在 Hausdorff 距离下：

* 若 $t_0\ne t_*$，整张 $Z$ 的像趋于以原点为中心的闭圆环 $t_0\le |Z|\le 1$。$t_0=1$ 时圆环退化为单位圆。
* 若 $t_0=t_*$，任何子列极限要么是这个闭圆环，要么是把半轴 $1,t_*$ 的一个椭圆绕中心旋转一段闭角区间得到的并集。方向按模 $\pi$ 计算。可能的单点区间对应一张椭圆。
* 若 $N=o(A^4)$，只能趋于单位圆或选定的单椭圆，后者允许取子列固定方向。更准确地说，在 $t_0<1$ 时，适当选择平面转动后必趋于选定的单椭圆。
* 每种 $0<t_0\le1$ 的完整圆环都可实现，甚至只用无镜面、普通根、图像孤立的原始解。单张选定椭圆及所有中间角区间也都能实现，见[路径定理](Arcs.zh.md)。沿弧长取样的极限见[位置分布](PositionLaw.zh.md)。

这里的集合极限与按弧长比例同步的[图形计数](../Words/README.zh.md)不同。集合极限丢失了沿途先后经过各处的顺序。一个圆环内可以有非常多条走法。

## 2　局部尺度与转数

以下使用原项目的[全局半径控制](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/UniformRadius.md)和[旋转率的指数估计](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/ExponentialPitch.md)。它们给出 $|Z|\le C$ 和 $|b|\le C_\delta e^{-c_\delta A^2}$。取
$$
 \varepsilon=A^{-2},\quad Y=X/A=\sqrt c\,Z,\quad
 e=S/|S|,\quad \Pi=\sqrt w\,e,\quad ds=A\sqrt w\,d\sigma .
$$
用 $\phi$ 给快振子定相，$k/A=\sqrt w\,U_0(\phi),\ k_s/A^2=w U_0'(\phi)$。写 $u=U_0^2/2,\ v=U_0'$，则 $T=(u-iv)e$。在慢时间 $\sigma$ 中，[快慢方程](../Mirror/Passage.zh.md)为
$$
 \dot Y=\Pi(u-iv),\qquad \dot\Pi=\Pi(-v/2-iu)D,\qquad
 \dot\phi=w/\varepsilon+U_0D/2,\qquad
 D=v\,\operatorname{Re}\frac{(a+ib)Y}{\Pi}
                  +u\,\operatorname{Im}\frac{(a+ib)Y}{\Pi}.             \tag{3}
$$
一切可沿周期延拓到全实轴。快相位严格增加，每周两个简单零点。平均场在 $b=0$ 时为
$$
                    \dot Z=\omega\Pi,\qquad \dot\Pi=-\omega Z .         \tag{4}
$$
在任意有界慢时间段上，以同一初值出发，(3) 的慢变量和 (4) 相差 $O(\varepsilon)$。事实上对零均值相位项取周期原函数，用 $\dot\phi$ 或直接用 $\varepsilon/w$ 分部积分，积分误差是 $O(\varepsilon)$。慢变量的导数一致有界，再用 Gronwall 不等式即可。光滑周期观测量的积分也有此误差。下文需要时只在实解的紧范围上使用该估计。

记
$$
 \mathcal E=w+|Z|^2,\qquad j=\det(Z,\Pi),\qquad
       B^2=\tfrac12\big(\mathcal E+\sqrt{\mathcal E^2-4j^2}\big),
 \qquad t=|j|/B^2 .
$$
以当前慢数据作 (4) 时，$Z,\Pi$ 描出的椭圆半轴均为 $B,Bt$。由于在一段固定长度的时间内即可看遍椭圆，$B\le 1+O(\varepsilon),\ Bt\ge\sqrt\delta-O(\varepsilon)$。从而 $j$ 在整条闭合曲线上同号且远离零。必要时反射平面，取 $j>0$。这样做只改变生成元旋转系数的符号，方程和估计不变。

取 $V=\Pi+iZ$，则 $\operatorname{Re}(V\overline\Pi)=w+j>0$。$V$、$\Pi$ 与 $T$ 的绕数相同。设总慢时长为 $\Sigma$，由 (4) 的 $\dot V=i\omega V$，
$$
                      2\pi N=\Sigma(\omega+O(\varepsilon)) .            \tag{5}
$$
事实上把真实的 $\operatorname{Im}(\dot V/V)$ 减去快相位平均，再用 $\varepsilon/w$ 乘零均值原函数。两端数据相同，边界差为零，故误差为 $O(\varepsilon\Sigma)$，即使没有预设周期下界也成立。于是该定向的转数为正。以下可用同一理由作整圈平均。

## 3　为什么平方和在任意长的周期上都被限制

在 $\phi=0\bmod P$ 取快返回，除去整体平面转动。商空间可用 $\mathcal E$ 和一个开圆盘中的点表示。先置
$$
  z_0=\frac{w-|Z|^2+2i Z\cdot\Pi}{\mathcal E},\qquad
  z=z_0\exp(i\,\operatorname{Im}z_0) .
$$
$|z_0|^2=1-4j^2/\mathcal E^2$。这些坐标实解析可逆。由 $z_0,\mathcal E$ 恢复两个向量的 Gram 矩阵，再取 $j>0$ 即可。第二步在半径 $r$ 的圆上把角度 $x$ 变为 $x+r\sin x$，导数正，圆心处的微分为恒等。所有真实截面点留在一个固定的闭子圆盘和正能量紧区间内，由解析性可略作扩大。还可在整个扩大乘积上使用快返回，因为 $w=\mathcal E(1+\operatorname{Re}z_0)/2$ 有正下界，走一个快周期只需 $O(\varepsilon)$ 慢时间。

在 (4) 中 $\dot z_0=2i\omega z_0$。换成以 $\phi$ 为独立变量的方程，在一阶平均场上还须除以 $w$，恰被第二步角度变换抵消。于是一次快返回 $T_b$ 在 $b=0$ 时满足
$$
       T_0(z,\mathcal E)
       =(R_{\varepsilon\Omega(\mathcal E)}z,\mathcal E)
                         +O(\varepsilon^2),\qquad
                  \Omega(\mathcal E)=4\omega P/\mathcal E.              \tag{6}
$$
误差在固定复邻域内全纯有界。这可直接在 $0\le\phi\le P$ 上对常微分方程作一次积分展开，其右端带因子 $\varepsilon$，所有实坐标函数均按实解析性复化。$b=0$ 时的反演 $(Y,\Pi,\phi)\mapsto(-\overline Y,\overline\Pi,-\phi)$ 在圆盘上恰是复共轭，故 (6) 可逆。

再核对扰动的方向。记 $\chi=Y\cdot e,\ \zeta=Y\cdot ie$。在时间 $\tau=s/A$ 中，(3) 给出的 $\mathcal E$ 的快相位平均导数为
$$
               \tfrac23\big((1-a)\chi+b\zeta\big).
$$
由 $d\tau/d\phi=\varepsilon/\sqrt w+O(\varepsilon^2)$，有
$$
  \partial_b(T_b)_{\mathcal E}
      =\varepsilon P\,\frac{2\zeta}{3\sqrt w}+O(\varepsilon^2+\varepsilon|b|).
$$
因为 $\zeta=-\sqrt c\, j/\sqrt w$，首项在整个扩大乘积上严格为负且绝对值至少为常数乘 $\varepsilon$。其余方向的 $b$ 导数为 $O(\varepsilon)$。用[不变圆盘引理](Disks.zh.md)即得 $\operatorname{osc}\mathcal E=O(\varepsilon)$ 在所有快截面点成立。相邻截面之间由 (3) 仍成立。这证明了 (1)。

## 4　从不变量读出整数比

每个起点向前走一个慢振子周期都能把 $|\Pi|^2$ 的两个极值读到 $O(\varepsilon)$ 的误差。整圈最大值为 $1$，最小值写为 $m$。设 $E_0$ 为曲线上某一点的 $\mathcal E$ 值。应力达到最大值的点，局部椭圆的最小平方半轴为 $E_0-1+O(\varepsilon)$，故 $m\le E_0-1+O(\varepsilon)$。同理在最小值点有 $E_0-m\le1+O(\varepsilon)$。因此
$$
              E_0=1+m+O(\varepsilon).
$$
同一论证还给出 $\min t=\sqrt m+O(\varepsilon)$。特别地，局部椭圆的半径区间随 $t$ 增大向内嵌套，在相同的 $E_0$ 下为
$$
         \left[t\sqrt{\frac{E_0}{1+t^2}},
                       \sqrt{\frac{E_0}{1+t^2}}\right].               \tag{7}
$$

在整圈积分 $\dot\phi$，并用 (4) 对 $Z\cdot\Pi$ 的导数求平均，得到
$$
   \varepsilon M P =\int_0^\Sigma w\,d\sigma+O(\varepsilon\Sigma),
       \qquad \int_0^\Sigma(2w-\mathcal E)\,d\sigma=O(\varepsilon\Sigma).
$$
第二式使用 $\frac d{d\sigma}(Z\cdot\Pi)=\omega(2w-\mathcal E)$ 在平均场上成立，再如 (5) 处理零均值部分。代入 (5) 即得 (2)。

## 5　慢轴角何时扫过整个圆周

用复数平方记
$\mathcal A=c\Pi^2+Y^2$，其模为 $cB^2(1-t^2)$。若 $t<1$，$\arg\mathcal A/2\bmod\pi$ 给出 (4) 所描椭圆的长轴方向。用原项目[选定轴比计算的式 (5) 至 (9)](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/SelectedEccentricity.md)，取那里两次修正后的复量 $\mathcal C=\mathcal A+O(\varepsilon)$。它在 (3) 上满足 $|\dot{\mathcal C}|\le C\varepsilon^2$，且从任意点开始，$T=\pi/\omega$ 后
$$
 \mathcal C(\sigma+T)-\mathcal C(\sigma)=
  i\varepsilon^2
   \frac{\pi\mathscr Q(c(1-t^2)^2/(4t^2))}{2\omega\sqrt c\,B^4 t^2}
            \mathcal C(\sigma)+O(\varepsilon^3).                       \tag{8}
$$
这里 $B,t$ 取该点的值。具体地，原稿对修正量求导，除以 $\varepsilon^2$ 后是一个光滑的相位周期函数。对它在固定时间 $T$ 上用第 2 节的平均估计，主项正是原稿式 (9)。含 $b$ 的误差由指数估计吸收。记 $r_0'=U_0^2/2-\gamma,\ \overline{r_0}=0$，则
$$
   \mathscr Q(y)=-\tfrac23\overline{r_0^2}
           -\tfrac{14}3\gamma^3+\big(\tfrac{23}{36}-\tfrac74\gamma^2\big)y .
$$
因而在 $0<t<1$ 中，(8) 的转速系数仅在 $t_*$ 为零。

现在取任意一列起点，假设 $t\to t'\in(0,1)$ 且 $t'\ne t_*$。在由此起至 $K\varepsilon^{-2}$ 的整段慢时间中，每步长度 $T$，(8) 使 $|\mathcal C|$ 的变化至多 $O(\varepsilon^3)$，因为主项与自身垂直。故总变化为 $O_K(\varepsilon)$。再由 (1)，$B,t$ 也都只变化 $O_K(\varepsilon)$，这里可在 $t'$ 的固定邻域中作连续性延拓。于是轴角每步以同一符号前进，步长与 $\varepsilon^2$ 同阶。取固定且足够大的 $K$，它会扫过所有模 $\pi$ 的角度至趋零的误差。即使时间段超过整圈也可这样做，因为周期延拓不增加图像。由第 2 节的局部平均，在极限图像中包含 (7) 对应的完整圆环。

## 6　合成整张图

取 Hausdorff 收敛子列，再取子列使 $\max t\to t_1$。沿每条闭曲线，$t$ 的值域是区间。因此每个 $t'\in[t_0,t_1]$ 都可由一列起点实现。所有极限点的半径都在 $[t_0,1]$ 中。若 $t_0<1$ 且 $t_0\ne t_*$，从最小轴比出发就得到全部圆环。若 $t_0=t_*<t_1$，从右边令 $t'\downarrow t_0$，仍得到全部圆环。若 $t_0=1$，(7) 和局部平均直接给出单位圆。

只剩 $t_0=t_1=t_*$。这时 $\mathcal A$ 一致远离零。各条曲线上的轴方向取值集在模 $\pi$ 的圆上紧且连通，其子列极限也是紧连通集，故为全圆、单点或闭弧。每个极限方向的完整椭圆都出现在极限图像内，因为从相应点向前走一个固定慢周期即可得到。反过来，任意点都属于以该点数据初始化的椭圆。这证明了全部必要条件。

若 $N=o(\varepsilon^{-2})$，由 (5) 及 $\dot{\mathcal C}$ 的估计，整圈 $\mathcal A$ 的振幅趋零。于是 $t$ 有唯一极限。若极限小于一，轴方向也只有一个极限方向（取子列后），由第 5 节只能是选定轴比。将长轴旋至固定方向就不必另取子列。

## 7　实现与区分

给定一个 $t'\in(0,1)$ 和它的任意小邻域，先在其中取避开 $t_*$ 的紧区间，且避开[轴角函数的临界点](../Mirror/README.zh.md)。[无界转数构造](../Mirror/Closing.zh.md)允许把所有半周的轴比限制在这个区间的一点附近，峰值可以任意大。确切地说，先在内点取横截往返，振子阶数增大时往返经过的轴比范围趋零，再缩小拼接误差。各慢半周内部由局部平均也在所需邻域中。对趋于该点的一列真解，定理二的第一项给出闭圆环。为避免选择内点随阶数变化带来的问题，也可以先固定区间，取任意这样的解列，再对 $\min t$ 取收敛子列，它的极限仍在此区间内。

最后用一列这样的区间向目标 $t_0\in(0,1]$ 收缩，每个区间取一张峰值够大、距相应圆环误差够小的图。因此包括 $t_*$ 和 $1$ 在内的每种完整圆环都能由无镜面、普通根、图像孤立的原始解逼近。若要求原序列的应力比严格大于某个给定的 $\delta<1$，取 $t_0\ge\sqrt\delta$ 并让各区间在 $\sqrt\delta$ 右边即可。另由原项目[选定轴比的存在性](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/SelectedEccentricity.md)，单张选定椭圆可以由转数一的嵌入解实现。

因此，哪怕同一极限应力比 $t_*^2$，完整的点集极限也可以是单张椭圆，或者是以它的两条半轴为内外半径的圆环。只看极值和局部振子不足以分辨两种情况。[后续证明](Arcs.zh.md)补齐了所有中间角度区间的实现。本文为解析研究稿，[Lean](Lean/README.md)核验了圆盘穿越、角度和计数等步骤，未涵盖全部解析构造。
