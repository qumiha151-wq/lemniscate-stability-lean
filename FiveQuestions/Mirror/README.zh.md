# 高应力时的反射、两个返回分支和四个闭合图形

[反射失效的指数尺度](Scale.zh.md)把最短支撑转数的对数与峰值应力直接比较。[定量延拓](Continuation.zh.md)和[长段的精确首项](BalancedPassage.zh.md)给出同一组转数与拐点数上有镜面、无镜面两类图形的同时构造。

[长周期反射与精确张数](LongReturns.zh.md)将条件放宽到 $\epsilon\log(2n)$ 充分小。它用[非负系数与实投影](LongHarmonic.zh.md)和[圆心处的直角坐标](Cartesian.zh.md)统一控制所有正半径。整数 $j=qn-2N$ 同时决定[整张图趋于椭圆还是圆环](ShiftGeometry.zh.md)。

[复相位线的证明](Shifted.zh.md)覆盖全部偏心率，允许支撑整数满足 $m\ge C n^2$。[同一组整数的张数](Multiplicity.zh.md)给出单段转数增大时张数从有界到无界的分界和精确上极限。

[二次范围的定理](Quadratic.zh.md)借助[反演和正系数估计](Coefficients.zh.md)将非圆紧区间的条件放宽到 $m\ge C n^2$，三图形计数相应放宽到 $M\ge C N^2$。

[非零旋转率的稠密性](Rotating.zh.md) · [不限制转数时的反例](Unbounded.zh.md) · [孤立图形的数目](Abundance.zh.md) · [标准映射的 Lean 引理](Lean/README.md)

**后续的统一结果。** [整个椭圆圆盘的两个角](DiskReturns.zh.md)允许指数长的支撑周期，覆盖圆极限，给出一个实解析相位方程。[一致的共振估计](Resonance.zh.md)在 $m\ge C n^3$ 时控制首个谐波。合起来得到[转数可以增长的三图形定理](ThreeFamilies.zh.md)，包括两张椭圆支的不同谱型和计数渐近式。[圆端点的精确共振阶数](CircleEdge.zh.md)把结论延伸到任意接近圆心的情形，给出[图形数恰为零至五的无穷多组整数](FiveShapes.zh.md)。下面保留所需的单次通过与固定阶数证明。

下面区分三个层次。即便最小应力也趋于无穷，自动镜面对称仍为假。固定非零转数并让最小应力与最大应力同阶，自动镜面对称成立。进一步，若限制最短支撑周期内的转角，允许整条闭曲线的转数无界，那么在非退化、非圆的极限椭圆区域内仍能完成计数，并能找出同一有理转角对应恰好四种图形的区间。

这是一份解析研究稿。它使用本项目早期复匹配稿的局部估计，给出一套缩短的非零性核验和新的返回方程。文末区分已由 Lean 验证的部分与仍依赖书面证明的部分。本文把旧稿的局部引理作为数学引理使用，未把当时尚未验证的自动反射结论当作前提。

## 1　约定与结论

取 $J_0$ 为四分之一转，$N_{\rm left}=J_0T$，

$$
 k_{ss}+k^3/2=-((aI+bJ_0)X)\cdot N_{\rm left},
 \qquad a^2+b^2=1,\quad a>0,\qquad
 S=\frac{k^2}{2}T+k_sN_{\rm left},\quad A^2=\max |S|.
$$

支撑周期指 $k,k_s,X\cdot T,X\cdot N_{\rm left}$ 同时返回的周期。一个支撑周期总转角为 $\alpha$，整条曲线在这个周期后转过 $\alpha$。于是最短支撑周期在 $\alpha/(2\pi)=p/q$ 为既约有理数时给出最短闭合周期，后者含 $q$ 个支撑周期。若 $\alpha/(2\pi)$ 无理，不会闭合。以下取正的转角，并以相似、镜像、遍历方向与起点为等价。区分最短闭合与重复覆盖。

**结论一，峰值不足。** [旋转膨胀解定理](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/RotatingExpanders/README.zh.md)给出原始闭合解，转数为零，$A\to\infty$ 且 $b>0$。若图像有直线反射，反射后的生成元有相反的旋转系数。两者相减得到一个非零转动场在整张图上切向。除转心外，沿曲线到该转心的距离必为常数，连续性排除经过转心的非平凡情形，故只能是圆，矛盾。交点处可从正则单支点延拓这个论证。这一族的最小相对应力趋于零。[过渡区构造](../Transition/README.zh.md)进一步给出最小应力与 $A^{2/3}$ 同阶、处处应力都大且没有镜面的零转数原始解。[循环闭合](../Cyclic/README.zh.md)在每个固定非零转数下也给出同阶的无镜面原始解，确定了结论二的临界幂次。

**结论二，固定转数。** 对每个正整数 $N$ 和每个固定 $\delta>0$，转数为 $N$ 的闭合解若 $A$ 充分大且 $\min |S|\ge\delta A^2$，则有镜面对称且 $b=0$。同一断言适用于 $\min |S|>K(N)A^{2/3}$，其中 $K(N)$ 足够大。在 $0<\delta<t_*^2$ 时，对每个充分大且与 $N$ 互素的 $M$，恰有三种原始图形有 $2M$ 个拐点。一种的极限为圆，另外两种的极限为同一轴比 $t_*$ 的椭圆。这里 $t_*\simeq0.38035$ 的精确定义在第 6 节。可重复覆盖原始曲线得到非原始曲线。

**结论三，保留自由轴比。** 固定正整数 $n$，令 $m$ 充分大，$\gcd(m,n)=1$。考虑最短支撑周期内有 $2m$ 个拐点，转角趋近 $n\pi$，极限振子轴比留在 $(0,1)$ 的某个紧子区间的高应力解。对每个第 4 节定义的平均参数 $j$，恰有两支支撑轨道。两支都反射对称，且 $b=0$。这个说法局部一致，即在任一这样的紧区间上有开邻域的参数化，极限在该区间的任何序列最终都在这两支上。参数化在端点附近可继续，不用以一个有限 $m$ 的观测轴比强行截断。

这两个分支的转角非常数。闭合成员由有理转角准确选出。在第 6 节的角度窗口中，给定同一有理转角和同一最短支撑周期的拐点数，恰有四个闭合图形。它们的转数可以随 $m$ 无界。这个区间内没有连续变化且彼此不相似的闭合曲线族。

## 2　第一谐波为什么不会消失

早期稿中，[内层方程](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/InnerObstruction.md)和[能量散射](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/EnergyScattering.md)分别要求一个极限非零。下面用同一条不变锥引理处理两者。这个步骤只需要非零性，不需要精确计算极限大小。

**引理**　令 $\mathcal H$ 为圆上零均值函数的复 $L^2$，$P_1$ 为频率 $\pm1$ 的正交投影，$D$ 为乘子 $-i/j$，$j\ne0$。设
$$
 V_{s+1}=(D+K/s+O(s^{-2}))V_s,
$$
其中算子 $P_1 K P_1$ 的对角元为零。设从 $s_0$ 起每一步与 $D$ 的算子范数差不超过 $\rho<1/4$，且 $\|(1-P_1)V_{s_0}\|<\|P_1V_{s_0}\|$。那么去掉 $D$ 在首频空间的旋转之后，$P_1 V_s$ 有非零极限。

写 $a_s=\|P_1V_s\|,\ r_s=\|(1-P_1)V_s\|$。在 $r_s\le a_s$ 时，扰动在两块上的范数之和至多 $\sqrt2\,\rho\|V_s\|\le2\rho a_s$，故
$a_{s+1}-r_{s+1}\ge(1/2-2\rho)a_s>0$。又
$r_{s+1}/a_{s+1}\le(r_s/(2a_s)+O(1/s))/(1-O(1/s))$，
所以 $r_s/a_s=O(1/s)$，例如充分大时以 $3/4$ 作收缩因子迭代。首频上的 $D$ 对角元为 $\mp i$，所以
$P_1(DK+KD)P_1=0$。展开两步得
$$
 \|P_1 V_{s+2}+P_1 V_s\|\le C a_s/s^2.
$$
从充分大指标开始，每种奇偶性的范数都被两个收敛的正乘积夹住。去掉首频旋转后的两步差绝对可和，一步差趋零，故两个子列有同一个非零极限。证毕。

### 进入锥的两次检查

采用 $U''=-U^3/2,\ U(0)=\sqrt2,\ U'(0)=0$，最小周期 $P$，$\kappa=2\pi/P$。
设 $u=U^2/2,\ v=U',\ g=u+iv,\ G=-iUg/2,\ q=\phi+G/4,\ H(q)=3G(\phi)/4$。此处 $q$ 是内层新相位，与覆盖分母无关。用 $\gamma=\overline u,\ c=3\gamma$。由
$(g')^2=-g(1+g^2)$ 可得在 $|\operatorname{Im}\phi|\le0.275$ 上 $|g|<1.49$。具体地沿竖线积分 $d|g|/ds\le(1+|g|)^2/(2\sqrt2)$，得到上界 $(\sqrt2+s)/(\sqrt2-s)$。因 $|G|/4<0.275$ 且 $\operatorname{Re}q'>0$，逆像 $\phi(q)$ 在实轴附近存在。又有
$q'=(15-3g^2)/16$，故在实 $q$ 上
$$
 \|H\|_\infty<0.83,\qquad \|H'\|_\infty<2.8,\qquad
 \|1/q'\|_\infty<2 .
$$

记 $\partial^{-1}$ 为取零均值的周期原函数，$P_0$ 去掉均值。

* 相位序列从 $V_1=H$ 出发，演化算子为 $D+\kappa P_0 H/s$。在 $s\ge5$ 时扰动范数小于 $1/4$。
* 能量序列从 $V_0=A_0$ 出发，其中
  $A_0(q)=[(1-g^2)/2-2g/c]/[(5-g^2)/4]$。演化算子为
  $D+K/(s+1/2)+L/(s+1/2)^2$，
  $K=\kappa P_0(H-H'\partial^{-1}/2)$，
  $Lf=(3\kappa/4)H'\langle Hf\rangle$。
  有 $\|K\|<2.11,\ \|L\|<1.49$，在 $s\ge9$ 时扰动范数小于 $1/4$。

这里用 $\kappa<0.85$。$H,H'$ 均值为零，故两个首频块对角元均消失。由于 $g(\phi+P/2)=\overline{g(\phi)}$ 对实 $\phi$ 成立，沿解析逆像延拓，这两个序列在实 $q$ 上均满足 $V(q+P/2)=\overline{V(q)}$。其正、负首频模相等。因此引理的非零极限保证正首频本身的极限非零。

[整数核验程序](cone.py)的输入和舍入规则见[内层方程第 5、6 节](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/InnerObstruction.md)。用网格 $2^{-155}$、频率 $|j|\le44$。振子起始多项式独立检验的压缩残差小于 $10^{-17}$，故原来的 $0.9$ 收缩常数与十倍残差半径仍适用。中间余项始终按权 $(3/2)^{|j|}$ 的绝对和控制，每次完整卷积后把未保留部分和舍入残差重新计入。只在最终比较时，对显式有限多项式改用 $(13/10)^{|j|}$，原误差不缩小。这个权仍大于 $\exp(0.275\kappa)$。

写 $\theta=\kappa\phi,\ E_\pm=\exp(\pm i\kappa q(\phi))$，$p=q'(\phi)$。代码中的相位多项式对应 $W_s=i^s V_s(q(\phi))$，能量多项式对应 $W_s=p i^s V_s(q(\phi))$。程序验证的两个加权绝对和上界为

$$
 \begin{aligned}
 \|W_5-(31/200)(E_++E_-)\|_{1.3}&\le0.098,\\
 \|W_9-(4/5)p(E_++E_-)\|_{1.3}&\le0.26872 .
 \end{aligned}
$$

第二式除以 $p$ 在实 $q$ 轴上至多放大两倍。若一个向量在 $L^2(dq/P)$ 中距 $\lambda(e^{i\kappa q}+e^{-i\kappa q})$ 小于 $\lambda$，则已严格进入锥。因为到锥界的距离是该目标范数的 $1/\sqrt2$。两个上界均符合要求。指数用 20 阶级数和余量 $3/21!$，指数的自变量范数由程序核对。运行方式为 `python -B cone.py`。无需数值积分或浮点库。

## 3　从局部散射到一次返回

本节列出从旧文使用的估计和它们对自由轴比的依赖，便于逐项检查。后两节将不再对轴角施加闭合方程。这个变化使得角速度函数在临界点导数消失时仍能计数。

### 3.1　两个散射量

在上半平面临界点，内层纵向变化满足
$dz/dq=(1-H(q)/z)^{-1}$。取 $\operatorname{Im} I$ 大，令入射条件 $q-z\to I$。出射相位记作 $F_{\rm sc}(I)$。归一化的横向振幅为 $r$，入射值为 $1$。从[内层散射](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/InnerScattering.md)与[能量散射第 3、4 节](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/EnergyScattering.md)得到

$$
 \begin{aligned}
 1/F_{\rm sc}'(I)-1&=C_J e^{i\kappa I}+O(e^{-2\kappa\operatorname{Im} I}),\\
 \int_{-\infty}^\infty\frac{\sqrt r\,A_0(q)}
                 {\sqrt z(1-H(q)/z)}\,dq
 &= C_E e^{i\kappa I}+O(e^{-2\kappa\operatorname{Im} I}),
 \qquad C_J C_E\ne0. \tag{10}
 \end{aligned}
$$

为解释第 2 节为何足够，两个原函数的 Borel 方程在零均值子空间上都含因子 $1-\zeta\partial^{-1}$。在 $\zeta=i\kappa$ 只有正首频出现奇点。扩充常量坐标及能量原函数的平均坐标以后，留数算子 $N_0$ 的像仍在这个首频内，且因首频对角元为零有 $N_0^2=0$。在 $z_0=\zeta-i\kappa$ 处作代换 $1+N_0\log z_0$，剩余系数为 $O(1+|\log |z_0||^2)$，可积。故原函数的 Borel 变换只有一个主极点和可积的余项。沿 $\zeta=i\kappa x,\ x\uparrow1$ 用第 2 节极限的 Abel 求和，主极点的系数正是相应极限乘非零常数。绕开此极点的两条 Laplace 射线之差得到 (10) 的首项。较高项来自上半平面周期函数在 $e^{i\kappa I}=0$ 处的可去奇点。这里使用的两个散射函数只取决于单位振子，与待选轴比无关。

### 3.2　局部平移坐标和移动的复临界点

令 $\varepsilon=1/(mP),\ \ell=\sqrt\varepsilon,\ \Delta=1/m$，按长度因子 $\sqrt{mP}$ 归一，取 $Y=X\sqrt\varepsilon,\ \Pi=\sqrt{\varepsilon |S|}\, S/|S|$，$w=|\Pi|^2$。单位振子相位为 $\phi$，每个快周期从 $\phi=0\bmod P$ 开始，慢时间为 $h=\varepsilon\phi$。使用[修正坐标](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/MirrorDefect.md)第 1 节。未修正的平均振子为
$$
 Y_\sigma=\gamma\Pi,\quad \Pi_\sigma=-Y/3,\quad h_\sigma=w,\qquad
 \Pi=e^{i\vartheta}B(\cos\xi+i t\sin\xi),\quad
 Y=\sqrt c\, e^{i\vartheta}B(\sin\xi-i t\cos\xi).
$$
这里 $\sigma$ 是慢振子的辅助时间。其两个不变量为
$E=B^2(1+t^2),\ J=\sqrt c B^2t$。$\omega=\sqrt{\gamma/3}$，平均相位 $\alpha_0=\xi+(1-t^2)\sin(2\xi)/(2(1+t^2))$。以 $\alpha_0/\Omega(e)$ 作局部时间坐标，$\Omega(e)=2\omega/e$，$e,j,\vartheta$ 为二阶修正后的不变量和轴角，$b=\varepsilon^2\beta$。高应力且相对应力下界为正时，[旋转系数指数估计](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/ExponentialPitch.md)保证候选解满足 $\beta=o(1)$。

设 $F_\beta$ 为一次快周期映射，$T_\Delta$ 为时间坐标加 $\Delta$。由[单次通过第 1 节](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/SinglePass.md)，存在局部全纯坐标 $H_\beta$，使 $H_\beta F_\beta=T_\Delta H_\beta$。时间修正为 $O(\varepsilon)$，其余分量为 $O(\varepsilon^2)$。图表在实部靠近零、虚部略高于下述临界高度的矩形里有效。该构造只需正则竖线上的小扰动估计，闭合角没有参与。这里用的是该文图表的逆。

让 $\mathcal R(s,e,j,\vartheta)=(-s,e,j,-\vartheta)$。原快周期满足 $\mathcal R F_\beta\mathcal R=F_{-\beta}^{-1}$。把 $H_\beta$ 换成
$$
 \frac12(H_\beta+\mathcal R H_{-\beta}\mathcal R)
$$
仍精确共轭到平移，且在稍小矩形中因一阶导数接近恒等阵而可逆。现在图表精确尊重反演。以下 $s,e,j,\vartheta$ 为这一图表的坐标。

取 $k$ 为离 $m/n$ 最近的整数，$\tau=k\Delta,\ a_0=\tau-1/n$。进 $k$ 个快周期，再把慢相位提升减 $\pi$，回到图表。记这个映射为 $D_\beta$，其增量为 $d=(d_s,d_e,d_j,d_\vartheta)$。整体正负号在此作了识别，轴角提升保持连续。增量独立于起始轴角，在 $s$ 中以 $\Delta$ 为周期，且 $\mathcal R D_\beta\mathcal R=D_{-\beta}^{-1}$。令 $p(e)=\pi/\Omega(e)$，$e_*=2\omega/(n\pi)$。给定 $0<t<1$，考虑 $j$ 靠近 $\sqrt c\,e_*t/(1+t^2)$。记 $d$ 的时间均值为 $\bar d$。[常规平均计算](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/MultiplePass.md)第 1 节给出

$$
 \begin{gathered}
 \bar d_s=\tau-p(e)+O(\varepsilon),\qquad
 \bar d_e,\bar d_j,\bar d_\vartheta=O(\varepsilon^2),\\
 \varepsilon^{-2}(\bar d_e,\bar d_j)\big|_{e=e_*}
     =\left(-\frac{2\pi j}{3\omega}\beta,
       -\frac{\pi c e_*}{6\omega}\beta\right)+O(\varepsilon).
 \tag{11}
 \end{gathered}
$$

这些估计在固定复邻域上成立，随参数可微。第二行是平均振子走半圈时两个不变量的一阶旋转改变量。二阶纯膨胀漂移关于反转为奇函数，整半圈积分为零。这里并未使用 $t=t_*$ 或轴角漂移为零。对称化图表不改变主系数，因为在 $e=e_*$ 上，去掉半圈后状态与起点相差 $O(\varepsilon)$，不变量的图表修正一阶导数为 $O(\varepsilon^2)$。

### 3.3　单侧 Fourier 估计

写 $S_0(e,j)=(\pi/2+i\rho(t))/\Omega(e)$，
$\rho(t)=\operatorname{atanh}t-t/(1+t^2)$，其中 $j/e=\sqrt c\,t/(1+t^2)$。取靠近 $(e_*,j,0)$ 的实基点 $c_m=(e_m,j_m,\beta_m)$，相距 $O(\varepsilon)$，令 $S_m=S_0(e_m,j_m),\ \mu=\exp(-\kappa\operatorname{Im}S_m/\varepsilon)$。定义
$$
 X=\mu\exp[-i\kappa(s-S_0(e,j)+S_m)/\varepsilon]
$$
并用 $X^+$ 表示在实参数上的共轭再全纯延拓。随文只在这一节用 $X$ 表示 Fourier 变量。由[多次通过第 2 节](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/MultiplePass.md)及[局部复匹配第 3 至 5 节](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/SinglePass.md)有

$$
 \begin{aligned}
 d&=\bar d+D^-(X,e,j,\beta)+D^+(X^+,e,j,\beta),\\
 D^-(0)&=0,\qquad D^-_e=O(\ell),\qquad D^-=O(1),\\
 A_m&=\ell^{-1}\partial_X D^-_e(0,c_m),\quad
 B_m=\partial_X D^-_j(0,c_m),\qquad |A_m|,|B_m|\asymp1 . \tag{12}
 \end{aligned}
$$

估计适用于固定小复圆盘与固定参数邻域。对单侧变化 $d^-=\bar d+D^-$ 还有
$$
 d^-_s=\tau-p(e+d^-_e)+S_0(e+d^-_e,j+d^-_j)-S_0(e,j)
           +\varepsilon U_m,\qquad U_m=O(1). \tag{13}
$$
这里 $U_m$ 全纯一致有界。为明确自由参数与图表改变的影响，下面列出局部估计要用到的全部非退化条件。

1. 上临界截面为 $P_+=0$，其中 $P_+$ 和 $P_-$ 是 $\Pi$ 及其共轭的独立复化坐标。在截面上 $P_-\ne0,\ Y_+\ne0$ 且 $\partial_\sigma P_+=-Y_+/3\ne0$。这些条件由 $0<t<1$ 保证，在任一给定紧区间上一致。入射和出射切点取在 $h=1/(2n)\pm\chi$，固定小 $\chi>0$。两段外区都是正则平均问题。
2. 从临界截面起沿平均流积分 $P_+P_-\,d\sigma$ 得局部时间 $T=-3P_-P_+^2/(2Y_+)+O(P_+^3)$，以 $I_0$ 记回推到截面所得的另外三个坐标。由单次通过稿式 (10) 和多次通过稿式 (9)，在 $|T|\ge C\varepsilon$ 上，修正的变量满足
   $|(T^\sharp)_h-1|\le C\varepsilon^2/|T|^2$，
   $|(I^\sharp)_h|\le C\varepsilon/|T|^2$，
   $|(E^\sharp)_h|\le C\varepsilon/|T|^{3/2}$。
   修正只用 $P_+$ 是简单零点、快相位的奇偶性和上述非零因子。取随参数移动的上沿 $s=S_0-r_0\Delta+\varepsilon(x-iH_0)$，$0\le x\le P$，$r_0$ 为最接近 $m/(2n)$ 的整数，$H_0$ 固定且充分大。积分即得 $|T|\asymp |h-r_0\Delta|+H_0\varepsilon$，$T=s+h-S_0+O(\varepsilon)$。入口时间偏移 $O(\varepsilon)$ 在改变图表后仍有这个界，并且可以用增大 $H_0$ 的办法吸收。在出射截面对照同一时钟得到 (13) 中的两个临界时间之差。
3. 在上沿，能量变差为 $O(\sqrt\varepsilon)$。把上沿水平和竖直移动一个有界的 $\varepsilon$ 倍数，消掉入射时间的首个修正。令 $h=r_0\Delta+\varepsilon v_0,\ P_+=\ell p_+$，得到第 3.1 节的散射问题，$I=-x+iH_0$。两端 $|v_0|>V$ 对振幅和已除以 $\ell$ 的能量变化的误差分别为 $O(1/V)$ 与 $O(1/\sqrt V)$。先在有限 $V$ 上取极限，再令 $V\to\infty$。横向变化为 $J(1/F_{\rm sc}'-1)$，能量变化除以 $\ell$ 为 (10) 第二行乘 $\sqrt{-2Y_+P_-/3}$ 的一个分支。两个乘数都非零。轮廓平移给首频额外乘上模有正上下界的因子，故 (10) 推出 (12)。
4. 参数依赖的临界高度已包含在 $X$ 里。把 Fourier 积分移到上沿，指数中该高度抵消，故负频第 $r$ 项系数至多为 $C\exp(\kappa r H_0)$。这给出固定圆盘与参数导数界。正频在此处指数小，去掉后对 (13) 的差用最大模原理即可。这个论证只用一次半周的局部通过，不涉及一个支撑周期末端的轴角取值。

以上四点也说明了为什么不能直接把横向散射当作下一次通过的相位差。它同时移动下一个复临界点，两个效应在 (13) 中抵消。留下的是小一阶的能量变化。

## 4　保留平均角动量，先不要求曲线闭合

固定 $j_0=\sqrt c\,e_*t/(1+t^2)$。在 $n$ 次连续通过上记
$s_i=s+i a_0+\sigma_i$，其中 $\sigma_i,e_i,j_i$ 为长度 $n$ 的周期列，$\langle\sigma_i\rangle=0$，括号表示离散平均。把 $d(i)=d(s_i,e_i,j_i,\beta)$ 代入

$$
\begin{aligned}
 \sigma_{i+1}-\sigma_i&=d_s(i)-a_0,\\
 e_{i+1}-e_i&=d_e(i),\\
 j_{i+1}-j_i&=d_j(i)-\Lambda,\qquad \Lambda=\langle d_j\rangle,\\
 \langle j_i\rangle+\Lambda/2&=j_0 . \tag{14}
\end{aligned}
$$

最后一个条件取每次通过的输入、输出角动量的共同平均。轴角由返回后再积分读出。由于 $na_0=(nk-m)\Delta$，$\Lambda=0$ 恰为去掉整体平面旋转的支撑返回条件。这个构造的优点是只需用两条均值方程解出能量和旋转系数。即使轴角关于偏心率的导数为零，方程仍不退化。

置 $c=(e,j,\beta)$，在本节矩阵中用 $c$ 表示自变量三元组。设
$$
 M(c)=(\bar d_s-a_0,\ \varepsilon^{-2}\bar d_e,\
                    j+\bar d_j/2-j_0).
$$
由 (11) 得 $M(c_m)=0$ 在 $(e_*,j_0,0)$ 邻域有唯一解 $c_m$，偏差 $O(\varepsilon)$。第一行的极限主元为 $-p'$，第三行为 $(0,1,0)+O(\varepsilon^2)$，第二行在 $\beta$ 列为 $-2\pi j_0/(3\omega)+o(1)$。其余导数有界，故逆一致有界。取此 $c_m$ 为 (12) 的基点。

用 $\zeta=e^{2\pi i m/n},\ x=\mu e^{-i\kappa s/\varepsilon},\ y=\mu e^{i\kappa s/\varepsilon}$。在 (14) 中把 $x,y$ 临时看作独立复数，令
$$
 X_i=x\zeta^i\exp[-i\kappa(\sigma_i-S_0(e_i,j_i)+S_m)/\varepsilon]
$$
并为共轭项作对应替换。在 $x=y=0$ 时，常值解的均值部分导数为 $DM$。零平均部分为三个前向差分，带有从 $e,j$ 到 $\sigma$ 的有界项及 $O(\varepsilon^2)$ 的扰动；前向差分在零平均列上可逆。这里固定 $n$ 是必要的。由逆函数定理，在 $|x|,|y|\le\varepsilon^8$ 上存在唯一近旁解，随变量全纯。具体地取未知量半径 $\varepsilon^2$，指数有界，一次求导损失至多 $C/\varepsilon$，均值方程除以 $\varepsilon^2$ 后扰动和其一阶导数至多 $C\varepsilon^6,C\varepsilon^5$。用中心逆矩阵作不动点迭代即得。在物理实轴上，非零 Fourier 项及其导数在固定小参数邻域内指数小，故唯一性扩展到该固定邻域。

**精确的奇性。** 在 (14) 的第 $i$ 个输入，三个坐标为 $(s_i,e_i,j_i)$，输出为 $(s_{i+1},e_{i+1},j_{i+1}+\Lambda)$。反演并逆向编号后，输入变成 $(-s_{-i},e_{-i},j_{-i}+\Lambda)$，新余量为 $-\Lambda$，新旋转参数为 $-\beta$。最后一式正好保持不变。由唯一性，
$$
 \Lambda(-s)=-\Lambda(s),\qquad \beta(-s)=-\beta(s).
$$
循环移标使 $s$ 增加 $a_0$，平移图表使 $s$ 增加 $\Delta$。二者生成 $(\Delta/n)\mathbb Z$，故这两个函数有公共周期 $\Delta/n$。特别地，$s=0,\Delta/(2n)$ 已经给出两个支撑返回，且 $b=0$。两者反演后都回到原有轨道，至多相差相位截面的重选和平面转动。还原位置时反演给出过相似中心的直线反射和弧长的反向，故有镜面对称。

## 5　为什么恰好是两支

由循环移标和全纯唯一性，
$\Lambda(x,y)=\sum\lambda_{rl}x^r y^l$ 只有 $r-l$ 为 $n$ 倍数的项。证明
$$
 |\lambda_{n0}|\asymp\ell^{1-n}. \tag{15}
$$

只在模 $T^{n+1}$ 的形式幂级数环中置 $x=\ell T,\ y=0$，没有在小圆盘之外求值。次数 $1\le h<n$ 的各站系数相差因子 $\zeta^{ih}$，故均值为零，旋转参数与 $\Lambda$ 的这些系数均消失。写

$$
 u_i=(e_i-e_m)/\varepsilon,\quad v_i=(j_i-j_m)/\ell,\quad
 w_i=(\sigma_i-S_0(e_i,j_i)+S_m)/\varepsilon,\qquad
 V_i=T\zeta^i e^{-i\kappa w_i}.
$$

逐次比较到 $n-1$ 阶得

$$
 u_{i+1}-u_i=A_m V_i+o(1),\qquad v_{i+1}-v_i=B_m V_i+o(1),\qquad
 w_{i+1}-w_i=-p' u_{i+1}+o(1). \tag{16}
$$

细节如下。设低阶归一化系数已有界。$X_i=\ell V_i$ 含一个 $T$ 因子，新阶的 $V_i$ 只用到低阶的 $w_i$。由 (12)，能量项多带一因子 $\ell$，故两个非恒定部分除以各自尺度后给前两式。均值部分的导数为 $O(\varepsilon^2)$，在当前阶的线性贡献是小扰动。对均值为零的列解差分即控制当前阶。再由 (13) 得精确的形式恒等式
$$
 \varepsilon(w_{i+1}-w_i)
 = \tau-a_0-p(e_{i+1})+\varepsilon U_m
   +S_0(e_{i+1},j_{i+1}+\Lambda)-S_0(e_{i+1},j_{i+1}).
$$
此处到 $n-1$ 阶 $\Lambda$ 仅有常数 $O(\varepsilon^2)$，$U_m$ 的正阶系数为 $O(\ell)$。除以 $\varepsilon$ 后得到第三式，归纳闭合。

对第三式再取差分，消去第一式。以 $V^{[h]}$ 表示第零站的 $T^h$ 系数，得到
$$
 V^{[h]}=(-i\kappa p'A_m)^{h-1}a_h+o(1),\qquad a_1=1,\qquad
 a_h=[T^{h-1}]\exp\left(
  \sum_{l=1}^{h-1}\frac{a_lT^l}{2-2\cos(2\pi ml/n)}\right),\quad h\le n .
$$
分母为正，所有项具有共同相位，故 $a_h>0$。固定 $n$ 时只有有限多种余数，$|V^{[n]}|$ 有正的一致下界。$n=1$ 直接取 $V^{[1]}=1$。

到第 $n$ 阶，三元组的未知系数在各站相同。扣除均值函数对它的线性变化后，$d_s,d_e,d_j$ 的源项分别记作 $s_n,e_n,j_n$。由 (12)、(16)，
$$
 s_n=O(\ell),\quad e_n=O(\varepsilon),\quad
 j_n=\ell B_m V^{[n]}+o(\ell).
$$
令 $L_m=D(\varepsilon^{-2}\bar d_j)(DM)^{-1}$，它一致有界。对三条均值方程消元得
$$
 \ell^n\lambda_{n0}=j_n-L_m(\varepsilon^2 s_n,e_n,\varepsilon^2 j_n/2)^t
                  =\ell B_m V^{[n]}+o(\ell).
$$
这就是 (15)。保留角动量参数以后不再有轴角源项，故不需要假设角度函数的导数非零。

Cauchy 估计给 $|\lambda_{rl}|\le C(C\varepsilon^{-8})^{r+l}$。回到实轴，在一周期上用变量 $2\pi nms$ 计算，所有次数超过 $n$ 的项之和在 $C^2$ 中是 $o(\ell^{1-n}\mu^n)$。常数项由奇性消失，首项为非零正弦，故只有第 4 节给出的两个简单零点。

**标号与不重复性。** 任一候选轨道可在 $\phi=0\bmod P$ 的截面中选一个接近平均相位零点的截面。固定 $n$ 次通过，平均轨道在每次半转时恰有一个这样的局部区段，平均相位速度有正下界。真实截面的步进在每个小区段均由同一平移图表给出。选取其它代表，要么在同一区段移动整数步，要么先循环移标再移动整数步。各区段间取 $k$ 步后与理想半转的偏差为 $O(\varepsilon)$，所以代表可以约到 $0\le s<\Delta/n$。若两个已约代表给同一条轨道，先作相应循环移标，此时剩余的截面移动在同一区段内，恰为整数个 $\Delta$。这也说明 $j_0$ 是这一图表下的轨道标号。反射把 $s$ 变号，不能交换这两个半周期相差的零点。支撑若为更短轨道的重复，同一重复因子必须同时整除 $m$ 和慢相位半圈数 $n$，与互素矛盾。

反过来，在紧的非退化非圆域内，最短支撑的 $m,n$ 必须互素。若公因子 $d>1$，将轨道以 $m/d$ 个快周期为间隔采样，得到模平面转动的 $d$ 周期列。极限列为一个定点，因为极限运动前进 $n/d$ 个半圈。极限返回导数为 $I+N$，$N^2=0$，由随不变量变化的周期函数求导即得。若列中有不同点，除以最大相邻差后取极限，得到和为零、非零且逐项以 $I+N$ 递推的 $d$ 周期差向量列。$(I+N)^d=I+dN$ 迫使差向量不变，矛盾。这里用到实平均的 $C^1$ 收敛，见[轴比选择第 1 节](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/SelectedEccentricity.md)。

## 6　精确的闭合计数和连续族问题

令 $r'=u-\gamma,\ \overline r=0,\ h_0=\overline{r^2}$。沿用[轴角漂移计算](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/SelectedEccentricity.md)和[有界转角定律](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/BoundedRotationLaw.md)，定义

$$
 D_0=\frac{2h_0+14\gamma^3}{3},\qquad
 B_0=c\left(\frac{23}{36}-\frac74\gamma^2\right),\qquad
 z=\frac{(1-t^2)^2}{4t^2},\qquad
 f(t)=\frac{3\pi}{32\gamma}(1+z)(-D_0+B_0z).
$$

两支精确支撑的转角为 $\alpha_{m,n}^\pm=n\pi+n\langle d_\vartheta\rangle$。在每个紧轴比区间内

$$
 \left(\frac mn\right)^2\left(\frac{\alpha_{m,n}^\pm(t)}{n\pi}-1\right)
       = f(t)+O(\varepsilon) \tag{17}
$$

在 $C^2$ 中成立。事实上常规平均给
$\varepsilon^{-2}\bar d_\vartheta=
\pi(-D_0+B_0z)/(4\omega\sqrt c\,B^4t^2)+O(\varepsilon)$，
其中 $B^2=e_* /(1+t^2)$。在两处给定的实 $s$ 上，正则区内的 (14) 对 $t$ 有固定小复邻域上的全纯唯一解。可直接用实时间长度的快周期映射在此复邻域的正则平均估计，非零 Fourier 项指数小，故 $O(\varepsilon)$ 误差由 Cauchy 估计可微两次。代入 $\varepsilon=1/(mP),\ P^2\gamma=8\pi$ 即得 (17)。两支的精确转角无须相同。

由 $u'^2=2u(1-u^2)$ 得
$\overline{u^2}=1/3,\ \overline{u^3}=3\gamma/5,\ \overline{u^4}=5/21$。所以 $B_0>0$，且
$\overline{u(1-u)(u-1/2)^2}\ge0$ 给 $\gamma\ge275/609>0.45$。因此
$D_0-B_0=2h_0/3+\gamma(119\gamma^2-23)/12>0$。$f$ 关于 $z$ 是开口向上的二次多项式，顶点 $z_c=(D_0-B_0)/(2B_0)>0$。它在 $0<t<1$ 只有一个临界点，是非退化极小点，唯一零点 $t_*$ 由 $z(t_*)=D_0/B_0$ 确定。

**一般的有理转角。** 每一支上给定任一既约有理数 $p/q$，求
$\alpha^\pm_{m,n}(t)=2\pi p/q$。在一个固定紧区间内，(17) 的一阶、二阶收敛保证每支至多两个根。具体地，在临界点小邻域内二阶导数严格为正，其余两侧的一阶导数各有固定符号。每个根产生一条原始闭合曲线，转数 $p$，拐点数 $2mq$。给定固定的 $m,n$，闭合参数至多可数，在两支的每个开区间中都稠密，并且不含非退化区间。稠密性由转角解析、非常数及有理数稠密性得到。这里的连续支撑族本身包括大量不能闭合的轨道。

**恰好四个。** 任取
$$
 \min f<d<f(1).
$$
固定 $n=1$，取最接近 $m^2/|d|$ 的正奇数 $q_m$，平局任选一个。规定最短支撑周期的转角
$\alpha=\pi(1-1/q_m)$，拐点数 $2m$。当 $m$ 大时，$-m^2/q_m\to d$，两支各有两个简单根，趋于 $f(t)=d$ 的两个不同根。固定正的 $\delta$ 小于两根平方的较小者。在 $A$ 充分大、$\min|S|\ge\delta A^2$ 的范围内，这四个根穷尽所有可能。理由是[有界转角定律](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/BoundedRotationLaw.md)对任何无镜面假设的候选序列同样成立，$d\ne f(1)$ 排除圆极限，最短支撑有 $2m>2$ 个拐点排除短周期支。其余候选必须进入上述两个紧的轴比小区间。四种图形的原始转数相同，均为 $(q_m-1)/2$，拐点数均为 $2m q_m$。这把原来[至少两种的构造](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/AngleSplitting.md)提升为所指条件下的确切计数。

**固定总转数。** 由[短周期定理](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/ShortPeriodClassification.md)和[三种镜面图形定理第 2 节](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/ThreeShapes.md)，对固定 $N$ 的原始曲线，$M,N$ 互素。短周期支给唯一的圆极限图形。其他支撑周期的转角最终恰为 $n\pi$，其中
$n=2N/\gcd(2N,M),\ m=M/\gcd(2N,M)$。由 (17) 或轴比选择，极限轴比只能为 $t_*$。在它附近，第 5 节给两支，(17) 给每支恰好一个根。因而所有此类曲线都有镜面，证明第 1 节结论二。若 $N$ 为负则调换方向。零转数在相对应力有正下界时不出现。由[应力间隙定理](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/StressGap.md)，总转数有界时最小应力若超过足够大常数乘 $A^{2/3}$，即落入相对应力有正下界的范围。

**严格边界。** 本篇的固定阶数论证没有统一控制 $n\to\infty$ 时的差分逆和高阶余项，也未覆盖相对应力趋零的一般轨道，或转数不固定时极限恰为圆的全部长支撑。若转数不受限制，[长周期的构造](Unbounded.zh.md)给出最小相对应力趋于一、无镜面且各自孤立的图形。[两次往返的位移](Rotating.zh.md)进一步保证旋转率非零，并能在一定范围内指定任意小的旋转率开区间。全局非平凡闭合连续族问题仍未解决。第 1 节的峰值反例已由此前的 Lean 项目验证；原有三种图形的对称分类保留了镜面假设。本文新增的不变锥、自由参数方程、复匹配在该参数域的应用和全计数依赖书面分析与所附整数程序，尚未作端到端 Lean 验证。
