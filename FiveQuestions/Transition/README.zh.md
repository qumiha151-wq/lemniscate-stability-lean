# 最小应力也趋于无穷的非镜面对称自相似曲线

## 1　定理与几何含义

设 $T=X_s,\ N=JT$，$J$ 为正向直角旋转，$k$ 是有向曲率。自由弹性流的相似方程在膨胀率为 $1$ 的规范中为

$$
 k_{ss}+k^3/2=-((1+i b)X)\cdot N,\qquad
 S=(k^2/2)T+k_sN,\qquad A^2=\max |S|.
$$

把平面与复数等同。下文曲线均为光滑闭浸入，计数时去掉平面相似、镜像、重参数与重复遍历。

**定理**　存在无穷多条两两不相似、原始、转数为零的闭合自相似曲线，满足

$$
 A\longrightarrow\infty,\qquad
 \min |S|\asymp A^{2/3},\qquad
 |b|\asymp A^{-2/3},\qquad
 L\asymp A,\qquad U=L\int k^2\,ds\asymp A^4 . \tag{1}
$$

所有这些曲线都没有直线反射对称。每条曲线恰有两个经过相似中心的参数点，均为简单拐点，两个点处的曲率导数大小不同。它们有中心对称。更具体地，对充分大的 $B$，能量不超过 $B$ 的这类图形至少有 $c_0 B^{2/3}$ 个，其中 $c_0>0$ 与 $B$ 无关。

因此只要求应力处处大于任意固定常数，仍推不出镜面对称。把生成元换成 $a^2+b_0^2=1$ 的规范时，缩放因子趋于 $1$，量级不变。这个例子落在最小应力与 $A^{2/3}$ 同阶的过渡区。不抵触固定非零转数、最小应力相对峰值有正下界时的[反射结论](../Mirror/README.zh.md)。

**方法。** 从两个中心拐点分别出发，形成两段高频振荡弧，在远端用一段短弧连接。短弧有两种独立的效应。横向偏移决定旋转系数，沿半径的位移差决定两臂振荡次数之差。两者分别由下文的 $I_\pm,D_\pm$ 给出。若一开始就规定连接短弧具有镜面对称，第二个自由度会消失，也就看不到这批解。

本文使用[已有的冻结方程和大应力校正](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/ReflectedScattering/FrozenScattering.md)作为出发点，下面给出所需推导。证明是解析构造加一个固定矩形的边界核验，新增部分尚未由 Lean 内核验证。

## 2　冻结连接和四个极限

设 $E=(0,1)$。冻结位置方向后，局部变量为曲率 $k$、导数 $v$、$p=E\cdot N$ 和 $q=E\cdot T$，自变量记为 $x$。方程为

$$
 k'=v,\quad v'=-k^3/2-p,\quad p'=-kq,\quad q'=kp,\qquad p^2+q^2=1. \tag{2}
$$

在短弧标记点取初值

$$
 k=K,\quad q=Q,\quad p=\sqrt{1-Q^2},\quad v=-K^2Q/(2p),
 \qquad (K,Q)\in{\cal R}=[1/32,5/16]\times[1/8,3/8]. \tag{3}
$$

在本节记 $W=(k^2/2)T+vN,\ a=|W|,\ H=W\cdot E,\ B_f=JW\cdot E$。于是
$$
 H=k^2q/2+vp,\quad B_f=k^2p/2-vq,\quad
 W'=-pN,\quad H'=-p^2,\quad H(0)=0,\quad B_f(0)>0.
$$

由 $|W'|\le1$ 和 $a^2=k^4/4+v^2$，解全局存在。$H$ 严格递减，否则在某个区间 $p=0$，方程和唯一性会给出直线。特别地 $a$ 无零点。

取单位振子 $U''=-U^3/2,\ U(0)=\sqrt2,\ U'(0)=0$，令 $P$ 为最小正周期，$u=U^2/2,\ V=U',\ \gamma=\overline u,\ c=3\gamma,\ \omega=\sqrt{\gamma/3}$。振子的导数以 $\phi$ 为自变量，横线表示一周期平均。沿 (2) 令

$$
 e=W/a,\quad \eta=E\cdot e,\quad \zeta=E\cdot Je,\quad
 k=\sqrt a\,U,\quad v=aV,\quad
 T=u e-VJe,\quad N=V e+uJe.
$$

有 $u^2+V^2=1,\ p=V\eta+u\zeta,\ q=u\eta-V\zeta$。写 $(\eta,\zeta)=(\cos\theta,\sin\theta)$，直接求导即有

$$
 a'=-pV,\qquad \theta'=pu/a,\qquad \phi'=\sqrt a+Up/(2a). \tag{4}
$$

定义两个横向极限和两个沿半径的位移极限

$$
 I_\pm=\lim_{x\to\pm\infty}\sqrt a\,\zeta,\qquad
 D_\pm=\lim_{x\to\pm\infty}
 \left(\int_0^x q(y)\,dy+\frac c2 a(x)\right). \tag{5}
$$

反演 $(k,v,p,q)(x)\mapsto(k,-v,p,-q)(-x)$ 保持 (2)。因此 $I_-(K,Q)=I_+(K,-Q)$ 且 $D_-(K,Q)=D_+(K,-Q)$。以下只需估计正端。

### 2.1　两次消去零均值振荡

设 $r_\phi=u-\gamma,\ \overline r=0$。引入

$$
\begin{aligned}
 \Psi &=U^3(\eta^2-\zeta^2/2)/6-UV\eta\zeta/2,\\
 \chi &=UV(\eta^2-\zeta^2)/3+U^3\eta\zeta/3,\\
 C &=\eta(r-cUV/6)-\zeta(U+cU^3/12),\\
 J_1&=\sqrt a\,\zeta-\Psi/a,\qquad
 D_1=\int_0^x q+c a/2-C/\sqrt a,\qquad
 \widehat h=-H-\chi/\sqrt a .
\end{aligned}
$$

因为 $(UV)_\phi=3V^2-2,\ (U^3)_\phi=6uV$，
$\chi_\phi=p^2-(1+\eta^2)/3$，$C_\phi=q-(c/2)pV$。代入 (4) 后得到

$$
 \left|\widehat h'-\frac{1+\eta^2}{3}\right|\le1.66\,a^{-3/2},
 \qquad J_1'=a^{-2}g_J,\qquad D_1'=a^{-3/2}g_D, \tag{6}
$$
其中
$$
\begin{aligned}
 g_J&=pU\left[-uV(\eta^2/3+\zeta^2/12)+(u^2/2+3V^2/4)\eta\zeta\right],\\
 g_D&=p(\eta L_1+\zeta L_2),\\
 L_1&=U(u/2+c/3-cu^2/6)-Vr/2,\qquad
 L_2=UV(1+cu/6)+ur .
\end{aligned}
$$

例如 $g_D=-p(UC_\phi/2+uC_\theta+VC/2)$，从这里展开可核对半径位移的符号。$\chi$ 对 $2\theta$ 的振幅为 $|U|/3$，$|\chi_\phi|\le2/3$，代入 (4) 得第一项界。有 $|\Psi|,|\chi|<0.472$。

先证 $-H\to\infty$。若 $-H$ 有界而 $a$ 无界，在 $a$ 很大的点之后，因 $|a'|\le1$ 存在任意长的区间保持 $a$ 很大，与 (6) 矛盾。若 $a$ 有界，取极限轨道，$H$ 在其上为一个严格负常数，然而 $p=0$ 强迫直线，给出 $H=0$，亦矛盾。因此两个尾端都逃向大应力区。在每个紧的初值矩形上进入任一充分高的尾截面的时间有统一上界，由 $-H$ 的单调性、连续依赖和有限覆盖可见。由 (6) 的可积性得到 (5) 的一致收敛和连续性。

还需要较小的尾误差。两项 $g$ 在 $\phi\mapsto P/2-\phi$ 下都变号，因为 $U,r$ 变号而 $u,V$ 不变。所以其周期平均为零。对 $g=g_J,g_D$ 分别取
$$
 (\rho,M,M_1)=(2,0.77,2.1),\quad(3/2,2,2),
 \quad |g|\le M,\quad |g_\theta|\le M_1 .
$$
对 $g_J$ 直接用 $|uV|,|\eta\zeta|\le1/2$。对 $g_D$，在第一象限 $0\le\phi\le P/4$ 有
$$
 r=-a_0 UV,\qquad (1-\gamma)/2\le a_0\le\gamma .
$$
事实上 $r+b_1 UV$ 两端为零，其导数为 $u-\gamma+b_1(1-3u^2)$。对两个端值 $b_1$ 分别检查二次式的一次变号即可得到上下界。振子的偶性和半周期对称给出其余区间。使用 $0.45694<\gamma<0.45696$ 有 $|UV|<0.88,\ |L_1|<1.69,\ |L_2|<0.88$。$p(\eta L_1+\zeta L_2)$ 及其角导数的模都不超过 $\sqrt{L_1^2+L_2^2}<2$，这是两个一次三角式乘积的倍角公式。

取零均值原函数 $G_\phi=g$。周期原函数的锯齿核给
$|G|\le PM/4,\ |G_\theta|\le PM_1/4$。由[整数振子检验](../Mirror/cone.py)，$P/4<1.86,\ 1.37083<c<1.37085$，且上面所用的 $\gamma$ 区间成立。若 $Y'=a^{-\rho}g$，写 $\lambda=\rho+1/2$，则
$$
 |(Y-G/a^\lambda)'|
 \le [M/\sqrt2+1.86(M_1+\lambda M)]a^{-\lambda-1}.
$$

在 $x=32$ 若 $-H>20,\ |J_1|<1.4$，则从此 $|\sqrt a\,\zeta|\le2$。的确在首次达到 $2$ 之前，$a\ge20$，由 (6) $\widehat h'>0.57$，从而 $a\ge19.78+0.57(x-32)$。积分 $|J_1'|\le0.77/a^2$ 并加上 $|\Psi|/a$ 排除首次达到。对两个 $Y$ 分别取 $J_1,D_1$，余量至多为
$$
 1.86 M/20^\lambda+
 \frac{M/\sqrt2+1.86(M_1+\lambda M)}{0.57\lambda\,19.78^\lambda}.
$$
两者分别小于 $0.0041,0.038$。在 $D_1(32)$ 中以 $-0.365 UV$ 近似 $r$，误差再加不超过 $0.095/\sqrt{20}$。故计算上可分别采用 $0.005,0.065$ 作总尾界。

### 2.2　矩形边界与内部

[有限区间核验](frozen.c)在四条边上覆盖 (3)，同时积分 $Q$ 与 $-Q$ 的轨道。使用上节尾界，[输出](frozen.txt)给出

| 边 | 该边上处处成立的估计 |
|---|---|
| $K=1/32$ | $I_++I_-<-0.02$ |
| $K=5/16$ | $I_++I_->0.16$ |
| $Q=1/8$ | $D_+-D_-<0.55$ |
| $Q=3/8$ | $D_+-D_->0.79$ |

四边上另有 $I_+>0.01$。后一个不等式可以传到内部，证明如下。取充分大的固定值 $H_0$，从每个初态前进到 $\widehat h=H_0$ 的尾截面。起始面 $H=0$ 对流横截，因为 $H'=-p^2<0$，终截面也横截。故两截面之间的轨道映射是局部微分同胚，无须全局单射。在终截面，$\sqrt a\,\zeta$ 和振子相位是局部坐标。的确，给定它们后 $\eta<0$，$-H=a\sqrt{1-I^2/a}$，其对 $a$ 的导数趋于 $1$，$\chi/\sqrt a$ 的导数趋零，均在有界 $I$ 上一致。因此终截面的 $I$ 在矩形内部没有局部极值。随 $H_0\to\infty$ 一致收敛，得
$$
              I_+(K,Q)\ge0.01\quad\text{在整个 }{\cal R}\text{ 上}. \tag{7}
$$
同理两端的横向极限都一致有界。这里没有使用极限映射本身可微或可逆。

## 3　从中心出发的振荡弧

取大半径 $R$ 和有界参数 $\beta$，设
$$
 \delta=R^{-2/3},\qquad \varepsilon=R^{-2}=\delta^3,\qquad b=\delta\beta .
$$

从 $X=0,\ k=0,\ k_s=\lambda R^2>0$ 出发，$\lambda=1/c+O(\delta^2)$。起始切向任选，稍后用平面转动来配对。以下把 $s$ 恢复为物理弧长。设
$$
 Y=X/R,\quad W=S/R^2,\quad w=|W|,\quad e=W/w,\quad
 \Pi=\sqrt w\, e,\qquad d(s/R)=\sqrt w\,d\sigma .
$$
取 $k/R=\sqrt w\,U(\phi),\ k_s/R^2=wV(\phi)$，$\phi(0)=-P/4$。设 $p_b=((1+ib)Y)\cdot N$。由 $S_s=-((1+ib)X\cdot N)N$ 和振子坐标可得

$$
 Y_\sigma=\Pi(u-iV),\qquad
 \Pi_\sigma=e(-V/2-iu)p_b,\qquad
 \phi_\sigma=w/\varepsilon+Up_b/(2\sqrt w). \tag{8}
$$

用 $\overline{u^2}=1/3,\ \overline{V^2}=2/3,\ \overline{uV}=0$，前两式的快相位平均为
$Y^0_\sigma=\gamma\Pi^0,\ \Pi^0_\sigma=-(1+ib)Y^0/3$。令 $z=\omega\sqrt{1+ib},\ \sigma_0=\pi/(2\omega)$，解为

$$
 \Pi^0=\Pi(0)\cos(z\sigma),\qquad Y^0=\gamma\Pi(0)\sin(z\sigma)/z. \tag{9}
$$

### 3.1　精确到过渡区的误差

写 $g=\sigma_0-\sigma$。对充分大的固定 $C_1$，在 $g\ge C_1\delta$ 上有
$$
 |\Pi-\Pi^0|\le C\varepsilon/g^2,\qquad
 |Y-Y^0|\le C\varepsilon/g,\qquad |\Pi|\asymp g . \tag{10}
$$
常数可依赖参数的固定有界范围。证明时先在 $|\Pi|\asymp g$、$|Y|$ 有界的首次退出区间内工作。(9) 给出平均轨道同样的可比性。取每个零均值振荡项的周期原函数 $B$。在 $Y$ 方程中 $|B|=O(g)$，对状态的导数为 $O(1)$。在 $\Pi$ 方程中相应的界为 $O(1),O(1/g)$，因为 $e=\Pi/|\Pi|$。用
$$
 B_\phi=\frac{\varepsilon}{w}\left[
 \frac{dB}{d\sigma}-D_{Y,\Pi}B\cdot(Y_\sigma,\Pi_\sigma)
 - B_\phi\,\frac{Up_b}{2\sqrt w}\right]
$$
分部积分，利用 $w_\sigma=O(g)$，两式振荡项的累积积分分别是 $O(\varepsilon/g),O(\varepsilon/g^2)$。对常系数线性平均场先用 Gronwall 得联合误差 $O(\varepsilon/g^2)$，再对 $Y$ 方程积分一次即得 (10)。$\varepsilon/g^3\le C_1^{-3}$，故能严格改善退出假设。特别地相位在该段递增，还有
$$
 \varepsilon\phi(\sigma)=\int_0^\sigma|\Pi^0|^2d\sigma
                  +O(\varepsilon(1+|\log g|)). \tag{11}
$$

### 3.2　给两种轨道选同一截面

在 $Y\ne0$ 处，以 $E_Y=Y/|Y|$ 代替第 2 节的 $E$，取
$$
 a=w/\delta^2,\quad
 \eta=E_Y\cdot e,\quad\zeta=E_Y\cdot Je,\quad
 I=\sqrt a\,\zeta,\quad \widehat H=a\eta+\chi/\sqrt a,\quad
 {\cal E}=w+|Y|^2/c .
$$
选固定的大数 $H_0$，在来向 $\eta>0$ 取 $\widehat H=H_0$。截面上的 $I,\phi\bmod P,\mathcal E$ 确定完整状态，允许整体转动。因为给定前两者就唯一确定足够大的 $a$，如第 2.2 节的导数检验，$\mathcal E$ 再给出 $|Y|$。振子相位与 $e$ 相对径向的夹角确定切法标架。

由 (9) 和 (10)，上述截面在 $g\asymp\delta\sqrt{H_0}$ 处达到，可以在包含此处的固定倍数区间内唯一连续选取。更详细地，$g=l\delta\sqrt{H_0}$ 时 $|\Pi^0|^2/\delta^2=\lambda\omega^2 l^2 H_0+O(1)+o_{H_0}(1)$，$|Y|\to1$ 且 $\eta=1+O(1/H_0)$。取两固定正数 $l$ 使主项系数分居 $1$ 两侧，先定大 $H_0$ 后令 $R$ 充分大。以 $x=R^{1/3}s$ 求导，$Y_x=\delta^2 T$，此处的场是冻结场的趋零扰动，故
$\widehat H_x=-(1+\eta^2)/3+O(H_0^{-3/2})+o_{H_0}(1)<-1/4$。以下 $o_{H_0}(1)$ 都指固定 $H_0$ 再令 $R\to\infty$。

### 3.3　两条独立的渐近量

令 $C_E=\pi^2/8-1/2,\ C_\phi=\pi^2/24-1/8,\ J_*=\pi/(4\sqrt c),\ C_*=\pi/(4\omega c)$。在中心来弧的截面上有

$$
 \begin{aligned}
 I^{\rm cen}&=J_* \beta+O(H_0^{-1})+o_{H_0}(1),\\
 {\cal E}^{\rm cen}&=\lambda(1+C_E b^2)
                +\delta^2[O(H_0^{-1/2})+o_{H_0}(1)],\\
 \varepsilon\phi^{\rm cen}&=\frac{\pi\lambda}{4\omega}(1+C_\phi b^2)
                   +o_{H_0}(\delta^2). \tag{12}
 \end{aligned}
$$

证明只需计算 (9) 的三个量。记 $\mathcal J=\operatorname{Im}(\bar\Pi Y)$，则 $I=\mathcal J/(\delta|Y|)$。平均系有
$(\mathcal J^0)_\sigma=b|Y^0|^2/3$ 和 $(\mathcal E^0)_\sigma=2b\mathcal J^0/3$。所以在上述末段把平均量移到 $\sigma_0$ 的误差分别为 $O_{H_0}(\delta^2),O_{H_0}(\delta^3)$。实际量与平均量的差由 (10) 分别控制在 $O(\delta/H_0),O(\delta^2/\sqrt{H_0})$。在 $\sigma_0$ 展开 (9)，
$$
 \mathcal J^0=\lambda\sqrt c\,\pi b/4+O(b^2),\qquad
 \mathcal E^0=\lambda(1+C_E b^2+O(|b|^3)).
$$
最后，$\int_{\sigma}^{\sigma_0}|\Pi^0|^2=O_{H_0}(\delta^3)$。将
$|\cos(z\sigma)|^2=(\cos(2\operatorname{Re}z\,\sigma)+\cosh(2\operatorname{Im}z\,\sigma))/2$
积分并展开即得 (12) 第三式。特别地，标量能量和相位中对 $b$ 的一阶修正都为零。

## 4　配对与闭合

令实际短弧在标记点满足
$$
 X=RE,\quad T=(\sqrt{1-Q^2},Q),\quad
 k=R^{1/3}K,\quad k_s=-R^{2/3}K^2 Q/(2\sqrt{1-Q^2}).
$$
用 $x=R^{1/3}s$，把曲率、曲率导数除以 $R^{1/3},R^{2/3}$。此时 $a=|S|/R^{2/3}$，$Y_x=\delta^2 T$。在任意固定长的 $x$ 区间上，缩放后的方程一致趋向 (2)，解及其一阶导数也一致收敛。

在负端沿原定向，在正端将参数反向，使两臂都朝标记点走。反向使 $T,N,k,S$ 变号，$k_s$ 不变，故 $\eta,\zeta,\chi$ 也变号。在两侧分别取第 3 节来向截面。由横截性和第 2 节的一致逃逸，固定充分大 $H_0$ 时这两个截面都在某个与 $R$ 无关的有界 $x$ 区间内。记 $o_*(1)$ 为先令 $R\to\infty$ 再令 $H_0\to\infty$ 时一致趋零的量，严格地说是绝对值的上极限趋零。由 (5) 得
$$
 I_-^{\rm join}=I_-+o_*(1),\qquad I_+^{\rm join}=-I_++o_*(1),\qquad
 {\cal E}_i^{\rm join}=\frac1c+\frac{2\delta^2}c(D_i+o_*(1)),\quad i=-,+ . \tag{13}
$$
最后一个等式用到 $|Y|^2=1+2\delta^2\int_0^x q+o_{H_0}(\delta^2)$，积分按原定向，正端反向并不改变位置。固定 $H_0$ 时，两端相位可取有界连续实值提升。先在矩形上提升冻结解的终相位，再按一致收敛选最接近的实值。这次选择对以后所有整数同时固定。

### 4.1　六个实变量与两个整数

引入有界实参数 $d_-,d_+$ 并取
$$
 \lambda_i=\frac1c[1+\delta^2(2d_i-C_E\beta^2)].
$$
令 $B_i=I_i^{\rm cen}-I_i^{\rm join},\
 e_i=c({\cal E}_i^{\rm cen}-{\cal E}_i^{\rm join})/(2\delta^2),\
 \Phi_i=\phi_i^{\rm cen}-\phi_i^{\rm join}$。由 (12) 和 (13) 有
$$
\begin{aligned}
 B_-&=J_*\beta-I_-+o_*(1),\qquad B_+=J_*\beta+I_++o_*(1),\\
 e_i&=d_i-D_i+o_*(1),\\
 \Phi_i&=C_*R^2+C_*R^{2/3}\big[2d_i+(C_\phi-C_E)\beta^2\big]
           +o_{H_0}(R^{2/3}). \tag{14}
\end{aligned}
$$

给定大正整数 $m$，令 $C_* R_0^2=mP$。取任一整数 $\ell$ 使
$$
 0.60\ \le\ \ell P/(2 C_* R_0^{2/3})\ \le\ 0.74 .
$$
在下表的六维长方体上应用 Poincaré–Miranda 定理。每一行的连续函数在该行变量的低端面上严格为负，高端面上严格为正，其他变量可任取。

| 变量 | 范围 | 函数 |
|---|---|---|
| $K$ | $[1/32,5/16]$ | $B_+-B_-$ |
| $Q$ | $[1/8,3/8]$ | $(\Phi_+-\Phi_--\ell P)/(2 C_* R^{2/3})-e_++e_-$ |
| $\beta$ | $[-M_b,0]$ | $B_+$ |
| $d_-$ | $[-M,M]$ | $e_-$ |
| $d_+$ | $[-M,M]$ | $e_+$ |
| $(R^2-R_0^2)/R_0^{2/3}$ | $[-M',M']$ | $\Phi_--mP$ |

具体地，先取 $J_* M_b>\max |I_+|+1$，$M>\max_i\max|D_i|+1$，再取 $M'>2M+|C_\phi-C_E| M_b^2+1$。因为 $R/R_0\to1$，第一行的主项是 $I_++I_-$，第二行的主项是 $D_+-D_--\ell P/(2C_*R_0^{2/3})$。第 2.2 节的四条边及 (7) 保证前面三行。余下三行由常数的选择保证。固定足够大的 $H_0$ 后，对所有足够大的 $m$，误差均小到保持这些严格符号。六行的公共零点给出
$$
 B_i=e_i=0,\qquad \Phi_-=mP,\qquad\Phi_+=(m+\ell)P.
$$
此时 $-M_b\le\beta\le-0.005/J_*$，且
$d_+-d_-=\ell P/(2C_*R^{2/3})+o_{H_0}(1)$ 有一致正下界。
由截面坐标的唯一性，可各自旋转两条来弧，与同一条短弧光滑连接。这里不用给转角再加一个有理条件，因为两臂的起点都在相似中心。

### 4.2　中心延拓与计数

从负端来臂的中心到正端来臂的中心所得弧长记为 $s_1$。两端均有 $X=0,k=0$。在每个这样的点 $s_i$，唯一性给出 $X(s_i+s)=-X(s_i-s)$，因为两边有相同初值和方程。连续作两次这样的延拓得到周期 $2s_1$，曲率的奇性给出转数为零。

说明这半个周期内部既无其他中心点，也只有一个非中心的 $X\cdot S=0$ 标记。在短弧上 $|Y|>1/2$，冻结量 $H$ 只有一个横截零点，紧区间上的一致一阶收敛保证标记唯一。在来弧上 $Y\cdot e>0$，这在 $\sigma$ 离开零点后由 (9) 和 (10) 得到。靠近末截面时用 $g\ge c_1\delta\sqrt{H_0}$，平均解的点积同 $g$ 同阶，误差为 $O(\varepsilon/g^2)$。靠近起点，令 $\tau=s/R$，由 $|Y|\le\tau$ 和应力方程有 $|e_\tau|\le C\tau$。因此
$$
 Y(\tau)\cdot e(\tau)\ge\int_0^\tau u(\phi(t))\,dt-C\tau^3
 \ \ge\ c_2\tau\min(1,\tau^2/\varepsilon^2)-C\tau^3>0 .
$$
最后一步利用 $\phi_\tau\asymp\varepsilon^{-1}$ 以及 $u$ 在起始相位有二阶零点、周期平均严格为正。

两中心点的 $k_s$ 之差等于 $2R^{2/3}(d_+-d_-)/c>0$。故它们不可能相差一个周期或被重复遍历混同，$2s_1$ 为原始周期。闭曲线的相似生成元在非圆时唯一。事实上两个生成元之差为处处相切的平面相似向量场。其流保持紧曲线，故膨胀率为零，也不能是非零平移，剩下的非平凡旋转只能给出圆。于是在膨胀率为 $1$ 的规范下相似中心和 $b$ 都确定，反射使 $b$ 变号。这排除了镜面对称，也说明比较构造中两个 $b<0$ 的解时只需考虑正向刚体运动和弧长参数的平移、反向。

从 $k_s$ 较小的中心点出发，任选行进方向，首次非中心标记给出相同的 $R,K,Q$，因为两种走法相差中心旋转。两点的 $k_s$ 给出 $\lambda_\pm$。再由这组完全确定的参数和统一选取的相位提升，(14) 左侧的实际相位差确定 $m,\ell$。故不同整数对给出不同形状。

### 4.3　量级

在每条来弧上 (10) 给出最大 $|S|$ 与 $R^2$ 同阶，最小 $|S|$ 不低于常数倍的 $R^{2/3}$。短弧对应的冻结应力在固定紧区间及整个初值矩形上有正下界，且有统一上界。于是全曲线的最小 $|S|$ 与 $R^{2/3}$ 同阶。来弧长度 $R\int |\Pi|d\sigma\asymp R$，短弧长 $O_{H_0}(R^{-1/3})$。弯曲积分上界由 $k^2\le2|S|$ 得到。下界只需在来弧内部固定一段 $\sigma$ 区间上用 $|\Pi|\asymp1$ 和 $\phi_\sigma\asymp\varepsilon^{-1}$，此时 $U^2$ 的正平均给出 $\int k^2 ds\gtrsim R^3$。这就证明 (1)。

每个充分大的 $m$ 有至少常数倍的 $m^{1/3}$ 个可选 $\ell$，对应的 $U\le C m^2$。对 $m\le\sqrt{B/C}$ 求和即得所声称的 $B^{2/3}$ 下界。这个计数不要求固定整数对的解唯一，也没有把一个连续族当作无穷多个离散分支。

## 5　固定区间核验的细节

程序 [frozen.c](frozen.c) 只用于第 2.2 节的边界。无需对越来越大的 $m$ 重新积分。计算采用标准二进制 64 位、就近舍入、禁用快速数学优化和乘加融合。下面说明舍入和截断的控制，相关有理数计算可用 [replay.py](replay.py) 核对。

取 $h=1/16$，共 $512$ 步，步内自变量为 $x=x_j+h z$。令 $f=-p,g=q$，中心和初始半宽为 $K,Q,d_K,d_Q$，每条边至多一个半宽非零。保留 $k,v,f,g$ 对这两个参数的一阶增量方向。由 (3) 在区间内的二阶导数界，$v,f$ 的额外误差分别不超过 $d_K^2+d_Q^2,d_Q^2$。各加 $2^{-34}$ 包含初始平方根、除法和线性系数的舍入。这里 $p>0.92$，$k,g$ 的初值和半宽均为精确二进制数。

每步保留 $m=13$ 阶，令 $u_j=[k^2]_j/2$，方括号为卷积。递推是
$$
 (k,v,f,g)_{n+1}=\frac{h}{n+1}
 (v_n,f_n-[ku]_n,[kg]_n,-[kf]_n).
$$
同时累加 $\int q$。沿用[第三能级核验第 4 节](../ThirdLevel/README.zh.md)的实中心、总偏差、扣除一阶项后的偏差和线性列表示。此处只要函数值包络。每步的四个非线性余项作为四个独立区间方向加入，下一步一起传递。积分的各个方向在步末直接取绝对和。以下给出本程序使用的数字。

* 以 $\max(|x|+r,|x|+\|l\|_1)$ 约束每个系数，$x,r,l$ 分别是中心、总偏差和线性行，余项不超过总偏差。入口检查保证四个初值的界为 $(10,31,3,3)$。卷积的减法改成加法，每个新系数乘 $1.001$ 再加 $10^{-5}$，四列从零至十三阶的和分别小于 $14,80,7,7$。
* 令 $\Omega_{ab}$ 为阶数至少 $m$ 的截断乘积绝对和，用 $\Omega_{ku}\le\sum_{j<m}|u_j|\sum_{i\ge m-j}^m|k_i|+14\Omega_{kk}/2$，其中 $14$ 可替换成当步 $k$ 的实际绝对和上界。令 $t=1/224$。程序上取
$$
 E\ge 2t\max\{8|v_m|,|f_m|+\Omega_{ku},\Omega_{kg},\Omega_{kf},|g_m|\}
$$
  各模均含输入偏差。若 $E\ge1/4$ 就细分。余下情形，四个状态尾项及积分尾项预算是 $(E/8,E,E,E,E)$。低阶驱动各占不超过一半，尾项的再次反馈相对各预算至多为
  $\max\{8t,t[1+3(14+E/8)^2/16],t[14+(7+E)/8],t\}<0.18$。按任意有限阶数归纳再取极限，即得收敛的尾界。
* 令 $\gamma_j=j2^{-53}/(1-j2^{-53})$。每个新系数的式子有至多两层长度不超过 $14$ 的和，两层乘法法则及常数缩放，任一标量项的路径少于 $160$ 次运算。缩放后的绝对和上界为 $(14^3/2+7)/16<87$。含线性行在内，每一类运算误差不超过 $87\gamma_{160}$。各输入方向按分量求绝对和不超过 $1$，$6\cdot87\gamma_{160}<10^{-11}$，故偏差和余项各补 $2^{-34}$ 足够。辅助半平方和正数尾量累加由 $(14^3+7)\gamma_{160}<2^{-34}$ 控制，驱动及末端均另加保护量。所有这些放大已在第一条的归纳中预留。
* 全程至多 $2052$ 列。步末旧列绝对和按分量不超过 $1$，线性行总范数不超过 $80$，积分中心和半径在每次成功的最后一步分别不超过 $40,1$，半径只增不减。中间各步积分中心的模还可用 $512h\cdot7$ 界定。合并中心、各列与余项的总量小于 $512$，路径少于 $2400$，$512\gamma_{2400}<2^{-32}$。程序在余项和末端用 $2^{-29}$ 保护。极小数处可对每个操作再计 $2^{-1074}$ 的绝对误差。末端实区间四则运算逐次加 $2^{-34}$，开方和倒数补 $2^{-29}$。末端先检查 $-H>20.01$、$399<a^2<600$ 所需的放宽界，所用倒数的分母大于 $4$。开方半宽直接用平方差公式。算 $D_1$ 时用 $c\in[1.37083,1.37085]$，尾界和最后比较均有严格余量。

进入本目录，用支持向量扩展的 Clang 和 Python 3 执行

~~~sh
python -B ../Mirror/cone.py
clang -O3 -ffp-contract=off -march=x86-64-v3 frozen.c -lm -o frozen
python -B replay.py ./frozen
~~~

Windows 使用随 Lean 分发的编译器时，后两行可改为

~~~powershell
leanc.exe -O3 -DLEANCC -ffp-contract=off -march=x86-64-v3 frozen.c -o frozen.exe
python -B replay.py frozen.exe
~~~

四条边分别用 $578,485,256,504$ 个闭子区间，合计 $1823$ 个，失败数为零，最大二分深度 $10$。每个子区间都检查两个符号的 $Q$。每次只有通过所有检验才会接受，深度耗尽直接报错。[运行记录](frozen.txt)保留了未取整前界的十进制摘要。使用 Lean 发行版的 C 编译器不意味着有限核验已获 Lean 证明。
