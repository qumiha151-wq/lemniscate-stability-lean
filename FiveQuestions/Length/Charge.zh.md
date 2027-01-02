# 自由弹性流的应力积分与一个有符号的长度判据

[只读终时的改进](Terminal.zh.md) · [从局部到全长](WeightedTravel.zh.md) · [拐点和自相似解](ChargeProfiles.zh.md) · [此前的正则化长度](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/Research/SaturationGeometry/StressScaleLength.md)

取光滑闭合平面自由弹性流 $X_t=-FN$，令
$$
 e=k^2/2,\qquad p=k_s,\qquad R=|eT+pN|,\qquad F=k_{ss}+k^3/2 .
$$
本篇研究一个标量
$$
                Q=p^2F^2+kpF F_s-e F F_{ss}.                         \tag{1}
$$
它在圆上为零。对一般自相似解，即使有旋转和高阶曲率零点，它的带权积分也有一个只用膨胀率和零点个数的[准确公式](ChargeProfiles.zh.md)。下面先给出它对一般解的意义。

## 1　适用于所有解的有限时间估计

对 $\mu>0$ 写
$$
    a_\mu(r)=(r^2+\mu^4)^{-1/4},\quad
    g_\mu(r)=\tfrac12(r^2+\mu^4)^{-5/4},\quad
    w_\mu(r)=\mu^4(r^2+\mu^4)^{-5/4}.
$$
为同时包含所有大应力，令
$$
      d\nu_\lambda(\mu)=\tfrac12(\lambda/\mu)^{1/2}\frac{d\mu}{\mu},
         \quad \mu\ge\lambda,\qquad
      \bar g_\lambda(r)=\int g_\mu(r)\,d\nu_\lambda(\mu)
$$
并以同一方式定义 $\bar a_\lambda,\bar w_\lambda$。这是一个概率平均。定义
$$
 \begin{split}
 h_\mu(k,p)&= e\,a_\mu(R)+e p\int_0^p
                            g_\mu(\sqrt{e^2+y^2})\,dy,\\
 J_\mu(t)&=\int h_\mu(k,p)\,ds,\qquad
 \bar J_\lambda=\int J_\mu\,d\nu_\lambda(\mu),\\
 \mathcal U_\lambda(S)&=
      \sup_{0\le u\le S}\left(-\int_0^u\!\!\int \bar g_\lambda(R)Q\,ds\,dt\right).
 \end{split}                                                         \tag{2}
$$
$\mathcal U_\lambda$ 非负，因为可以取 $u=0$。不同点和不同时间的正负贡献先抵消，再取上确界。

**定理 A。** 取 $S\le\lambda^{-4}$。存在绝对常数 $C$，使得
$$
 \boxed{\displaystyle
 \lambda\max_{0\le t\le S}L(t)
        +\max_{0\le t\le S}\bar J_\lambda(t)
        +\int_0^S\!\!\int \frac{\lambda^{1/2}F^2}{(\lambda^4+R^2)^{3/8}}\,ds\,dt
 \le C\big(\lambda L(0)+\bar J_\lambda(0)+\mathcal U_\lambda(S)\big).} \tag{3}
$$
不限制总能量、转数、拐点数、应力比或应力零点的时空结构。

从任一固定正时刻重新记时，$\bar J_\lambda(0)=O(1+\log(1/\lambda))$，见第 4 节。于是只需证明
$$
           \mathcal U_\lambda(\lambda^{-4})=O(\log(1/\lambda))
                    \quad(\lambda\downarrow0)                         \tag{4}
$$
便有 $L(t)=O(t^{1/4}\log t)$。反过来，任何超出此长度上界的解，都必须有一列 $\lambda\downarrow0$ 使 (4) 左侧除以对数趋于无穷。此处未证明 (4) 对所有解成立。原项目的[任意转数例子](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/README.md)表明，若能普遍证明 (4)，所得长度阶数不能再减。

## 2　为何选择这个积分

先以 $r$ 作应力自变量。$a'_\mu(r)=-r g_\mu(r)$，且
$a_\mu(r)-2r^2g_\mu(r)=w_\mu(r)$。写 $a,g,h,w$ 省去下标。直接微分，或先在 $p$ 上作一次分部积分，可得
$$
 \begin{aligned}
 h-p h_p&=e a(R),& h_{pp}&=e g(R),\\
 h_k-(h_p)_s&=k a(R)-e g(R) F,&
               (a(R))_s&=-g(R)pF .
 \end{aligned}                                                       \tag{5}
$$
第三式可这样核对。把第一式对 $k$ 求偏导，再用 $p_s=F-ke$ 和 $h_{pp}=eg$。最后一式只用 $(R^2)_s=2pF$。所有量在 $R=0$ 处光滑。这个构造从两条要求得到。希望 $h-p h_p$ 是带权的弯曲能，又希望 $h$ 对 $p$ 为偶函数。第一式对 $p$ 求导便确定 $h_{pp}$，再取 $h(k,0)=e a(e)$ 就得到 (2)。

纯法向参数满足
$$
 k_t=-F_{ss}-k^2F,\qquad p_t=(k_t)_s-kFp,\qquad
                              (ds)_t=kF\,ds .
$$
因此
$$
 \begin{split}
 h_t+kFh
   &=(h_k-(h_p)_s)k_t+kF(h-ph_p)+(h_p k_t)_s\\
   &=-w(R)F^2-g(R)Q+
               \partial_s\{h_p k_t+a(R)(pF-kF_s)\}.                 \tag{6}
 \end{split}
$$
第二步使用 $(pF-kF_s)_s=k_{ss}F-kF_{ss}$。原本仅含一个速度因子的项完全抵消。切向速度 $V$ 只需在通量里再加 $Vh$，其中 $k_t$ 仍取纯法向的读数。闭合积分得到
$$
                J_\mu'=-\int w_\mu F^2\,ds-\int g_\mu Q\,ds .        \tag{7}
$$

这和[高频相位不等式](HighFrequency.zh.md)使用同一个应力。这里在原始切片上先保留正的正则尺度，因而有带余项的等式，且能穿过曲率及其导数同时消失的时刻。

## 3　从等式恢复全长

因为 $h_{pp}\ge0$，$h$ 对 $p$ 为偶函数，
$$
 h_\mu(k,p)\ge h_\mu(k,0)= e a_\mu(e)
                                  \ge e/\sqrt{\mu^2+e}.
$$
对 $\mu\in[\lambda,2\lambda]$ 积分，得 $\bar J_\lambda\ge c B_\lambda$，这里 $B_\lambda$ 为[带权穿越定理](WeightedTravel.zh.md)的量。还可直接比较
$$
 \bar g_\lambda(r)\asymp(\lambda^4+r^2)^{-5/4},\qquad
 \bar w_\lambda(r)\asymp\lambda^{1/2}(\lambda^4+r^2)^{-3/8}.          \tag{8}
$$
第一式仍只需上述小段给下界。对第二式，若 $r\le\lambda^2$ 即按同一段估计。否则在 $\mu=\sqrt r$ 分割，两侧用 $w_\mu\le\mu^4 r^{-5/2}$、$w_\mu\le1/\mu$，积分即得上界。在 $[\sqrt r,2\sqrt r]$ 两者同阶，给出下界。

将 (7) 作概率平均，从初时积到任何 $u\le S$，
$$
     \bar J_\lambda(u)+\int_0^u\!\!\int\bar w_\lambda(R)F^2\,ds\,dt
              \le\bar J_\lambda(0)+\mathcal U_\lambda(S).
$$
固定 $\lambda>0$，有限时段上所有交换积分有光滑性与 (8) 作保证。用上一式控制 $B_\lambda$ 的上确界及带权耗散，代入带权穿越定理 (1)，再用 $\lambda^4 S\le1$，得到 (3)。

特别地，有两个只要求单侧控制的推论。若 $Q$ 的负部除以 $(\lambda^4+R^2)^{5/4}$ 后在 $[0,\lambda^{-4}]$ 上的时空积分为 $O(\log(1/\lambda))$，由 (8) 即可。也可只要求几乎每个时刻有
$$
       -\int \bar g_\lambda Q\le
             \theta\int\bar w_\lambda F^2+b_\lambda(t),\qquad
       \theta<1,\quad
       \int_0^{\lambda^{-4}}(b_\lambda)_+\,dt=O(\log(1/\lambda)).
$$
在等式中直接吸收即可。后一版本允许相当大的局部负值和部分耗散损失。下一节后给出不含速度高阶导数的版本。

## 4　初值只付一次对数

记
$$
 b_\mu(k)=e\int_0^\infty g_\mu(\sqrt{e^2+y^2})\,dy
    =\frac{I}{2}\frac{e}{(e^2+\mu^4)^{3/4}},\qquad
 I=\int_0^\infty(1+y^2)^{-5/4}dy .
$$
把 $a_\mu(R)$ 写成 $\int_{|p|}^\infty y g_\mu(\sqrt{e^2+y^2})dy$，便有
$$
 \begin{split}
 h_\mu&=|p|\,b_\mu(k)+h_\mu^{\,0},\\
 h_\mu^{\,0}&=e\int_{|p|}^\infty
          (y-|p|)\,g_\mu(\sqrt{e^2+y^2})dy,\qquad
                          0\le h_\mu^{\,0}\le\sqrt e .                \tag{9}
 \end{split}
$$
第一项是 $k$ 经过一元原函数 $\int_0^k b_\mu(v)dv$ 后的总变差密度。若曲率在有限多个区间单调，这一项的积分至多是这些区间数乘 $C(1+\log_+(\max|k|/\mu))$。后文还要用较准确的极限，[拐点稿](ChargeProfiles.zh.md)给出其首项。

这里说明对任意光滑初值可以从一张正时间的切片开始。在归一化弧长 $z=s/L\in\mathbb R/\mathbb Z$ 下取切向速度 $V$，满足
$$
         V_s=\langle kF\rangle-kF,\qquad V(0)=0 .
$$
可将参数零点沿纯法向移动。这时
$$
 k_t+L^{-4}k_{zzzz}
 =-\tfrac52 k^2 L^{-2} k_{zz}-3kL^{-2}k_z^2
                           - k^5/2+V L^{-1} k_z .
$$
把已知的光滑正长度 $L(t)$ 看作时间系数。用
$\|f\|_\rho=\sum_j (1+|j|)^2 e^{\rho|j|}|\widehat f_j|$。右端在此范数的有界球上到去掉多项式权重的范数局部 Lipschitz，常数对 $\rho\ge0$ 一致。理由是指数权次乘，至多取两阶导数，去均值原函数及其在零点的取值在无多项式权的范数下有界。

从任意起点 $t_0$ 取 $\rho(t)=t-t_0$。线性推进的第 $j$ 个因子为
$\exp(-(2\pi j)^4\int_s^t L^{-4})$。它从 $s$ 时刻无多项式权的空间到 $t$ 时刻有权空间的范数至多 $C(1+(t-s)^{-1/2})$，由
$(1+|j|)^2\exp((t-s)(|j|-c|j|^4))$ 的上界得到。同阶空间间则一致有界。故 Duhamel 积分在短时间段的上述范数上确界下是闭球上的压缩，初始范数有限，时间可以按 $L$ 的两侧界和初始范数上界统一选取。在零指数权下同样有唯一性，所以这个解就是原光滑解。在任一有限光滑时间段，未加指数权的初始范数有共同上界。从任意正时刻稍早起步即得该切片曲率实解析。恒定曲率单独处理，其余情形导数在紧圆上只有有限个零点。由 (9) 及 $\mu\ge\lambda$ 得定理 A 所用的初值界。

## 5　只用应力、弹性力和弧长伸缩的版本

记
$$
 Y_\mu=R^2+\mu^4,\qquad l=R^2/Y_\mu,\qquad
 z=kF/Y_\mu,\qquad A=e^2/R^2,\qquad B=p^2/R^2 .
$$
先用 $R>0$ 的点，最后在零点用连续公式。令
$$
 \mathcal H_\mu
  =\tfrac74-\tfrac54 A+\tfrac34\,kF/R^2
      -\tfrac{15}8 Bz+\tfrac18 B(1-\tfrac52 z)^2 .
$$
下式中只用 $l\mathcal H_\mu$，在 $R=0$ 规定为零。

**定理 B。** 设在 $R>0$ 上有
$$
             -\tfrac1{16}R^2\le kF\le 2R^2 .                        \tag{10}
$$
若此条件从某时刻起持续成立，则 $L(t)=O(t^{1/4}\log t)$。更一般地，令
$$
 \mathcal X_\mu=
    a_\mu(R) F^2
       \left(\tfrac12 l\mathcal H_\mu-1+\tfrac5{16}(1-l)\right)_+ .
$$
只需满足
$$
 \int_0^{\lambda^{-4}}\!\!\int\!\int
            \mathcal X_\mu\,d\nu_\lambda(\mu)\,ds\,dt
                                = O(\log(1/\lambda)).                \tag{11}
$$
这个积分只在违反 (10) 的地方计入。$kF$ 是纯法向运动的弧长元对数导数。这里不需在切片上计算 $F_s,F_{ss}$。条件 (10) 本身很强，例如在非零的正局部极小曲率处要求二阶导数为零。式 (11) 容许违反它。

**验证。** 将 (7) 的右边换号，在 $F_{ss}$ 项上作一次分部积分。用 $g=g_\mu,\ a=a_\mu$，得到 $-J_\mu'$ 的积分密度
$$
 (a-(R^2+e^2)g)F^2+eg F_s^2+(2kp g+e g_s)F F_s .
$$
这里 $g_s=-(5/2)g\,pF/Y_\mu$。在交叉项中取出 $(3/2)kp g F F_s$ 再分部积分，用
$(kp)_s=p^2-2e^2+kF$。余下的平方配方给出准确恒等式
$$
 \begin{split}
 -J_\mu'=\int\left[
   \frac{g}{2}\left(kF_s+\frac p2(1-\tfrac52 z)F\right)^2
                +a(1-\tfrac12 l\mathcal H_\mu)F^2\right]ds .          \tag{12}
 \end{split}
$$
这也核对了 $R=0$ 时的延拓。特别地
$$
               J_\mu'+\tfrac5{16}\int w_\mu F^2
                                     \le \int\mathcal X_\mu .         \tag{13}
$$

为核对支撑，固定 $A,B,l$，写 $x=kF/R^2$。用 $z=lx$ 化简，
$$
 \mathcal H_\mu=
    \tfrac{15}8-\tfrac{11}8 A+\tfrac34 x
                        -\tfrac52 B l x+\tfrac{25}{32} B l^2 x^2 .
$$
它对 $x$ 是凸的。在 $x=-1/16$ 处至多
$15/8+7/64+25/8192<2$。在 $x=2$ 处等于
$2+B(11/8-5l+25l^2/8)$，至多 $2+11(1-l)/8$，由括号关于 $l$ 的凸性即得。因此在 (10) 内
$$
        1-\tfrac12 l\mathcal H_\mu\ge(1-l)(1-11l/16)
                                  \ge\tfrac5{16}(1-l).
$$
式 (13) 取概率平均并代回[带权穿越定理](WeightedTravel.zh.md)便得结论。

条件 (4) 可以保留全部空间和时间抵消。(11) 是一个偏强的局部充分条件，没有从光滑性推出它。下篇证明 (4) 中同一个 $Q$ 的无截断积分对所有闭合自相似解恰好等于一项拐点计数，并说明为什么此前达到对数长度的例子也满足 (4)。
