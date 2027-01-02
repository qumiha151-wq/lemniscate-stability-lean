# 一处椭圆运动怎样限制整条闭合曲线

[归一化与椭圆](Envelope.zh.md) · [原项目的指数估计](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/ExponentialPitch.md) · [直径的联合分布](DiameterLaw.zh.md) · [一般的能量与拐点](AllMoments.zh.md)

## 1　无需先假设整圈应力下界

取闭合自相似解的相似中心为零，生成元 $d=a+ib,\ a^2+b^2=1,\ a>0$，取非圆解。应力向量和振子常数为
$$
 S=(k^2/2)T+k_sN,\quad S_s=-(dX\cdot N)N,\qquad
     \gamma=\overline{U_0^2/2},\quad c=3\gamma,\quad
                    U_0''=-U_0^3/2,\quad U_0(0)=\sqrt2,\ U_0'(0)=0 .
$$
设 $A^2=\max|S|$，$\mathcal L$ 为任一支撑周期的长度。使用以下逐点量，
$$
 r=\sqrt{|S|},\qquad R^2=r^2+|X|^2/c,\qquad
       H=\det(X,S/r),\qquad j=H/R^2 .                                 \tag{1}
$$
$r=0$ 时将 $S/r$ 置零，$R=0$ 时令 $j=0$。有 $|j|\le\sqrt c/2$。以 $X/\sqrt c,S/r$ 为两个列向量作用在单位圆上，所得椭圆的两半轴平方和为 $R^2$，短长轴比 $t$ 满足 $t/(1+t^2)=|j|/\sqrt c$。共线时椭圆退化为直径。

**局部定理。** 给定 $0<\eta<\sqrt c/2$，存在只依赖于 $\eta$ 的常数 $D_0,C,\kappa>0$。如果曲线上**有一个点** $s_0$ 满足 $D=R(s_0)\ge D_0,\ |j(s_0)|\ge\eta$，则
$$
                          |b|\le C e^{-\kappa D^2}.                    \tag{2}
$$
如果再有 $\mathcal L\le e^{\kappa D^2}$，整条曲线上还有
$$
            |R^2-D^2|+|H-H(s_0)|\le C .                               \tag{3}
$$
特别地 $A$ 与 $D$ 同阶，$\min |S|\ge c_\eta A^2$，并且 $t/(1+t^2)$ 的振幅为 $O_\eta(A^{-2})$。定理允许曲线在检验点之外的行为起初完全未知。(2) 不要求周期上界。(3) 需要周期上界。

[先前的证明](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/ExponentialPitch.md)在全圆上使用 $\min|S|\ge\delta A^2$，构造一个角动量修正后沿周期积分。这里还要构造一个能量修正，并在两者的比值中去掉一个往复项。这样才能在局部比较的适用区域内保持轨道，直至得到矛盾。

## 2　局部坐标与两项平均

将长度按检验点的 $D$ 缩放，
$$
 \tau=s/D,\qquad\varepsilon=D^{-2},\quad Y=X/D,\quad
 w=r^2/D^2,\quad e=S/|S|,\quad \chi=Y\cdot e,\quad \zeta=Y\cdot ie.
$$
在 $w>0$ 时写
$$
 E=R^2/D^2=w+(\chi^2+\zeta^2)/c,\quad
 h=H/D^2=-\zeta\sqrt w,\quad V=\chi\sqrt w .
$$
取振子相位 $\phi$，使 $k/D=\sqrt w\,U_0(\phi)$、$k_s/D^2=w U_0'(\phi)$。置 $u=U_0^2/2,\ v=U_0'$，$p=a\chi-b\zeta,\ q=b\chi+a\zeta,\ l=pv+qu$。沿 $\tau$ 的导数记作点。沿用[原稿式 (1)](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/ExponentialPitch.md)，
$$
 \dot\chi=u-\zeta ul/w,\quad \dot\zeta=-v+\chi ul/w,\quad
 \dot w=-vl,\quad \dot\phi=\varepsilon^{-1}\sqrt w+U_0l/(2w).          \tag{4}
$$
写此算子为 $\varepsilon^{-1}\sqrt w\,\partial_\phi+\mathcal L_b$。固定 $\chi,\zeta,w$ 作相位平均，得
$$
 \begin{aligned}
 \overline{\mathcal L_b h}&=-\frac{b |Y|^2}{3\sqrt w},&
 \overline{\mathcal L_b E}&=\frac23((1-a)\chi+b\zeta),\\
 \overline{\mathcal L_0 V}&=\frac{cw-|Y|^2}{3\sqrt w},&
 \overline{\mathcal L_0 B(E,h,w)}
               &=-\tfrac23\chi\,\partial_w B\big|_{E,h}.
 \end{aligned}                                                       \tag{5}
$$
这里只用 $\overline u=\gamma,\ \overline v=\overline{uv}=0,\ \overline{u^2}=1/3$。这些是**局部**平均，尚未对支撑返回积分。

## 3　第二个指数精度的量

固定开区域
$$
                   E>e_0,\qquad h/E>j_0,                             \tag{6}
$$
其中 $e_0,j_0>0$ 只依赖于 $\eta$，稍后选定。这里 $w\asymp E$ 且 $|Y|^2\asymp E$，因为 $h^2\le w |Y|^2$。不假设 $E$ 有上界。在此区域可构造单值、相位周期的量 $\widehat h,\widehat E,\widehat V$，它们与原量之差均为 $O(\varepsilon)$。存在 $\kappa_0>0$，令
$$
                  \Delta=b^2+\varepsilon |b|+e^{-\kappa_0/\varepsilon},
$$
则一致有
$$
 \begin{aligned}
   \dot{\widehat h}&=-\frac{b |Y|^2}{3\sqrt w}+O(\Delta\sqrt E),\\
   \dot{\widehat E}&=\tfrac23 b\zeta+O(\Delta\sqrt E),\\
   \dot{\widehat V}&=\frac{cw-|Y|^2}{3\sqrt w}
                              +O((\varepsilon+|b|)\sqrt E).            \tag{7}
 \end{aligned}
$$

下面给出构造，以免在能量上直接套用不满足奇偶条件的递推。取 $f_0=h$ 或 $E$，寻找
$$
          \sqrt w\,\partial_\phi f_n=-\mathcal L_0 f_{n-1},
                        \qquad \overline{\mathcal L_0 f_n}=0.          \tag{8}
$$
用 $\chi,\zeta$ 次数一，$E,h,w$ 次数二，$f_n$ 为 $2-2n$ 次齐次式。使用单项式
$$
      g(\phi)\chi^i E^l h^m w^\alpha,\qquad
       i=0,1,\quad l,m\ge0,\quad 2\alpha\in\mathbb Z .
$$
由 $\zeta=-h/\sqrt w,\ \chi^2=c(E-w)-h^2/w$ 得到唯一表示。两种变换
$$
   (\chi,\zeta,\phi)\mapsto(-\chi,\zeta,-\phi),\qquad
   (\chi,\zeta,\phi)\mapsto(\chi,-\zeta,\phi+P/2)
$$
保持 $w$，$P$ 是振子周期。$\partial_\phi,\mathcal L_0$ 均与第一种反交换，与第二种交换。$f_0$ 在第一种下为偶，第二种下 $h$ 奇、$E$ 偶。

先取满足 (8) 第一式的零均值原函数 $\tilde f_n$，它保持 $f_0$ 的两种奇偶性。其余平均有形式
$$
       \overline{\mathcal L_0\tilde f_n}
             =\chi\sum_{l,m}a_{lm}E^l h^m w^{-n-l-m}.
$$
对 $h$，$m$ 为奇数。对 $E$，$m$ 为偶数。利用 (5)，应当加上
$$
          \frac32\sum_{l,m}
          \frac{a_{lm}}{1-n-l-m} E^l h^m w^{1-n-l-m}.                 \tag{9}
$$
唯一可能的零分母在 $f_0=E,\ n=1,\ l=m=0$。此时整项平均为零。事实上 $\mathcal L_0 E$ 在固定 $w$ 后关于 $\chi,\zeta$ 是一次齐次式，取相位原函数后仍然如此。由 (4)，$\mathcal L_0\tilde f_1$ 关于 $\chi,\zeta$ 只有零次与二次项。其平均又必须对 $\chi$ 奇、对 $\zeta$ 偶，不可能有这些次数。故此步不加修正。其余分母绝对值都至少为 $n/2$。这样 (8) 对两个初值都能一直进行。

为说明在无上界区域上的精度，记系数的范数为各系数和一阶相位导数的上确界之和。每做一步，指标总大小 $1+i+l+m+|\alpha|$ 只增加有界常数。因为 (4) 作用在一个因子上，其余幂不动，新增的 $\chi^2$ 只要化简有界次。于是第 $n$ 步的 $\mathcal L_0$ 在不计输出导数的系数范数中至多损失 $Cn$。取零均值原函数就恢复一阶导数。为产生 (9) 再做一次 $\mathcal L_0$，代价 $Cn$ 被分母抵消。归纳得 $f_n$ 的系数范数至多 $C^{n+1} n!$。

在 $E=1$、$h/E\ge j_0$ 的紧集上估计每个单项式，其大小至多为常数的 $n+1$ 次幂乘系数范数。再由齐次性恢复任意 $E\ge e_0$，有
$$
 |f_n|\le C^{n+1}n! E^{1-n},\qquad
 |\mathcal L_b f_n|\le C^{n+1}(n+1)! E^{1/2-n}.
$$
后一项换为 $(\mathcal L_b-\mathcal L_0)f_n$ 时还可乘 $|b|$。取 $N=\lfloor k_0/\varepsilon\rfloor$，$k_0>0$ 充分小，使上述界乘 $\varepsilon^n$ 后到 $N$ 为止的逐项比至多 $1/2$。故 $\sum_{n=0}^N\varepsilon^nf_n-f_0=O(\varepsilon)$，而剩余导数 $\varepsilon^N\mathcal L_0f_N$ 至多为 $C\sqrt E e^{-\kappa_0/\varepsilon}$。在 $b\ne0$ 时再加 $\varepsilon p_b$，其中
$$
    \sqrt w\,\partial_\phi p_b=
       -(\mathcal L_b-\mathcal L_0) f_0+
                    \overline{(\mathcal L_b-\mathcal L_0)f_0}
$$
并取零均值。$p_b$ 为零次齐次，$\mathcal L_b p_b=O(|b|/\sqrt E)$。由 (5)、$1-a=O(b^2)$ 和前述估计，得到 (7) 前两式。对 $V$ 只加 $\varepsilon$ 乘 $\sqrt w\,\partial_\phi$ 下 $\overline{\mathcal L_0V}-\mathcal L_0V$ 的零均值原函数即得第三式。

## 4　两个方向同时控制

写
$$
                      J=\frac{\widehat h-b\widehat V/2}{\widehat E}.
$$
则 $J=j+O(\varepsilon+|b|)$，且
$$
         \boxed{\displaystyle
        \dot J=-\frac b{3\sqrt w}\left(\frac c2-2j^2\right)
                      +O(\Delta/\sqrt E).}                             \tag{10}
$$
先对 $\widehat h/\widehat E$ 求导，括号内为 $|Y|^2/E-2j^2$，因为 $\zeta=-h/\sqrt w$。减去 $b\widehat V/(2\widehat E)$ 的导数后，$|Y|^2/E$ 变成 $(|Y|^2+cw)/(2E)=c/2$。由 (6)、(7)，替换带帽量的误差均在 (10) 的界内。这里导数是每一点的真实导数。

可先反射平面使 $b\ge0$，再反向遍历使检验点 $h\ge\eta$。由[全局半径与旋转率估计](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/UniformRadius.md)，当 $A\to\infty$ 时有 $b\to0$。检验点的 $|j|\ge\eta$ 与 $|H|\le\sqrt c Rr$ 已给出 $A\ge\eta D/\sqrt c$。这里也可直接用[非零旋转率下支撑数据有界](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/UniversalPitch.md)推出 $b\to0$。

取 $e_0=\eta/(2\sqrt c),\ j_0=\eta/4$。假如
$b\ge e^{-\kappa_0/(2\varepsilon)}$，则 $\Delta=o(b)$。在区域 (6) 内 $|Y|^2/\sqrt w\ge c_\eta\sqrt E$，所以 $\dot{\widehat h}<0$。在 $J=\eta/2$ 的边界上，$|j|\le3\eta/4$，由 (10) 又有 $\dot J<0$。从检验点**向后**走，只要留在区域中，就有
$$
                       \widehat h>\eta/2,\qquad J>\eta/2 .
$$
第一式由严格单调，第二式由首次接触时的导数符号得到。两个不等式使 $h>\eta/3,\ j>\eta/3$，再用 $h\le\sqrt c E/2$ 可知不可能到达 (6) 的边界。于是可以向后走完整个支撑周期。所有带帽量在支撑返回时重复，包括相位的周期函数，这与 $\widehat h$ 严格单调矛盾。因此 (2) 成立。

最后，在 $1/2<E<2,\ j>\eta/2$ 上，由 (2)、(7)，$\widehat E,\widehat h$ 的变化率都至多 $C e^{-\kappa_1D^2}$。选择更小的 $0<\kappa<\kappa_1$。若 $\mathcal L\le e^{\kappa D^2}$，在 $\tau$ 时长 $\mathcal L/D$ 内变化量为 $o(\varepsilon)$。原量与修正量相差 $O(\varepsilon)$，因此到达上述区域边界之前的任一时刻都仍有 $E=1+O(\varepsilon),\ h=h(s_0)+O(\varepsilon)$。这排除了首次离开。恢复量纲即为 (3)。

## 5　从单点得到两种情形

考虑一列 $A\to\infty$ 的支撑，取任意趋于无穷的比较尺度 $B$，令
$$
       \ell=\min\{\log(2+\mathcal L),\log(2+1/|b|)\}=o(B^2),           \tag{11}
$$
$b=0$ 时第二项按无穷计。若 $\min |S|/A^2\to0$，则对每个固定 $d_0>0$，
$$
            \sup_{\{R\ge d_0 B\}} |j|\longrightarrow0                 \tag{12}
$$
（空集取零）。否则在违反 (12) 的点应用 (2)，使 (11) 中只有第一项可能小，再由 (3) 得全圆相对应力有正下界，矛盾。特别地 $B=A$ 时，在任意可见尺度上都只剩直径。此结论容许 $\mathcal L$ 比 $A$ 的任何固定幂都大。

若 $\min |S|/A^2\to t_0^2>0$，取 $B=A$ 并假定 (11)。由[椭圆定理第 2 节](Envelope.zh.md)，所有点 $|j|$ 均远离零。在一点使用 (2)、(3)，可知整圈轴比一致趋于 $t_0$。这里用局部平均读出椭圆两半轴，即沿一个固定振子周期，$r$ 逼近两半轴之间的所有值。因此[位置分布稿](PositionLaw.zh.md)中的轴比混合在此范围只含一项，轴比不等于 $t_*$ 时，归一化弧长的位置极限唯一且旋转不变。无需给周期一个固定多项式上界。

(11) 也可以只对最短支撑周期检查。闭合分母的增加不改变 $R,j$ 及其周期。若存在两个相差固定量的正局部轴比，一处的 $R$ 与 $A$ 同阶，则必有指数长的支撑周期和指数小的旋转率。以上只给必要条件。

[高应力下的旋转率定理](../Mirror/Rotating.zh.md)表明，(2) 中的指数小不能直接改成精确为零。最小与最大应力之比趋于一时，仍有非零旋转率的孤立解。该构造未给出 (2) 中指数的最优常数。
