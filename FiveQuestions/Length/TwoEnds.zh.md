# 从两端的数据排除中间的应力塌陷

[空间与时间的归一化](Heat.zh.md) · [半径判据](Radius.zh.md) · [正应力弱解](Regularity.zh.md)

在高频极限的正应力方程中，曲线的速度大小沿一个时间方向扩散，方向角沿相反方向扩散。下面给出一个局部定理。已知解可以有任意大的速度大小。只在**左端**给它的上界和一阶空间估计，在**右端**给方向角的一阶空间估计。结论是它在中间也有上界。这里的速度指对空间参数的导数，和曲线随时间移动的速度不同。

## 1　短时间内的两端估计

相位圆周长为 $\mathcal P>0$。取[热方程稿](Heat.zh.md)式 (5) 的归一化，令
$$
 Z_a=r(\cos\theta,\sin\theta),\quad \rho=r^{-2},\qquad
 D(r)=r^{-4},\quad G(r)=r^{-3}.
$$
这里 $r$ 已经除去位置的时间尺度。固定 $a$ 取对数时间导数，得到
$$
 \begin{aligned}
  r_\tau&=(D(r)r_a)_a+G(r)\theta_a^2-r,\\
  \theta_\tau&=-(D(r)\theta_a)_a .
 \end{aligned}                                                       \tag{1}
$$
这是[正则性稿](Regularity.zh.md)的 (8)、(9) 经同一缩放得到的。

**定理。** 给定 $m,B>0$。设 $[0,l]$ 上有 (1) 的光滑解，$r,\theta_a$ 空间周期，$\theta$ 允许有固定的绕行增量。若
$$
 r\ge m,\qquad
 \|r(0)\|_{H^1}+\|\theta_a(l)\|_2\le B ,
$$
则存在只依赖于 $m,B,\mathcal P$ 的 $l_*>0,C<\infty$，使 $0<l\le l_*$ 时有
$$
                   \sup_{[0,l]} \|r\|_\infty\le C .                  \tag{2}
$$
所以在这些条件下存在 $\rho$ 的统一正下界。证明分为两件事。先构造一条可控的短时间解，再证明任何满足给定下界的光滑解都等于它。仅在一个有界球中作不动点不能完成第二件事。

以下所有常数只依赖于以上数据。对角度减去空间线性绕行项和右端的平均常数后使用周期范数。线性项的斜率由 $B/\sqrt{\mathcal P}$ 控制，减去的平均常数不进入方程。

## 2　带有统一界的解

记两端指定的数据为 $r_0,\theta_l$。另造一条解 $(R,V)$，满足 $R(0)=r_0,V(l)=\theta_l$。在正向时间解 $R$，在反向时间解 $V$。在各自正向的时间 $s$ 上使用范数
$$
       \|y\|_{\mathcal X}=\|y\|_{C H^1}
                  +\|y_{aa}\|_{L^2_{s,a}}+\|y_s\|_{L^2_{s,a}} .
$$
基准方程 $y_s-D(r_0)y_{aa}=f$ 在 $l\le1$ 上满足
$$
             \|y\|_{\mathcal X}\le C(\|y(0)\|_{H^1}+\|f\|_2).         \tag{3}
$$
乘 $-y_{aa}$ 积分即控制前两项中的空间导数，再由方程控制 $y_s$ 和均值。线性解可用三角多项式投影取得，投影方程有同一估计，因 $-y_{aa}$ 仍在投影空间。取弱极限后时间上的 $H^1$ 连续性也可用傅里叶级数证明，对尾部的导数平方积分在时间上作差，用 $2\|y_{aa,\rm tail}\|_2\|y_{s,\rm tail}\|_2$ 估计。线性唯一性用同一能量估计。

取半径 $B_1$ 充分大且固定，考虑满足两端数据的 $\mathcal X$ 闭球中的输入对，范数用两项之和。用一维不等式
$\|z\|_\infty^2\le C\|z\|_2(\|z\|_2+\|z_a\|_2)$，可得
$$
 \sup_s\|R(s)-r_0\|_\infty\le C_{B_1} l^{1/4},
 \qquad
 \|y_a\|_{L^2_s L^\infty_a}\le C l^{1/4}\|y\|_{\mathcal X}.           \tag{4}
$$
第一式用 $\|R(s)-r_0\|_2\le\sqrt l\|R_\tau\|_2$。两个具有相同起点的输入之差也有相应的第一式，右边用 $C l^{1/4}$ 乘差的范数。因此 $l$ 足够小时 $m/2\le R\le C$。

将 (1) 的两个主项都冻结为 (3)，把其余项用输入对计算。主项差形如 $(D(R)-D(r_0))y_{aa}$，其余非线性项只有有界光滑系数乘两个一阶导数，以及零阶项。由 (4)，两个右端的 $L^2$ 范数之和至多 $C_{B_1}l^{1/4}$，在此球中关于输入的 Lipschitz 常数也至多 $C_{B_1}l^{1/4}$。取 $B_1$ 超过 (3) 中初值贡献之和的两倍，并取 $l$ 足够小，得到所需的不动点。特别地，
$$
              \|R\|_{\mathcal X}+\|V\|_{\mathcal X}\le C .
$$

## 3　方向角的一个时间估计

比较两条解时，要将可能很大的 $r$ 与 $V_\tau$ 配对。这里补上所需的空间上一致估计。令 $s=l-\tau,\ z=V_a,\ d=D(R)$，则
$$
 z_s=d z_{aa}+2d_a z_a+d_{aa}z,\qquad
 \int_0^l(\|d_a\|_\infty^2+\|d_{aa}\|_2^2)\,ds\le C .
$$
后一式由 (4) 和 $R$ 的范数界得到。对第一式乘 $-s z_{aa}$，用 $\sup\|z\|_2\le C$ 及
$\|z\|_\infty^2\le C(1+\|z_a\|_2^2)$，得到
$$
 (s\|z_a\|_2^2)' + c_1 s\|z_{aa}\|_2^2
 \le \|z_a\|_2^2+
       C(\|d_a\|_\infty^2+\|d_{aa}\|_2^2)(1+s\|z_a\|_2^2).
$$
其中 $c_1>0$。这个测试可先用光滑近似的系数，在反向时间对 $V_s=(dV_a)_a$ 解线性方程。取正卷积光滑化，端外用反射延拓，所有系数界保持一致。乘 $-V_{aa}$ 给出 $\sup\|z\|_2^2+\int\|z_a\|_2^2\le C$，所用的系数是 $\|d_a\|_\infty^2$。线性方程的唯一性保证极限就是 $V$。于是
$$
         \sup s\|z_a\|_2^2+\int_0^l s\|z_{aa}\|_2^2\,ds\le C .
$$
再用一维不等式，
$\|z_a\|_\infty\le C s^{-1/2}(1+(s\|z_{aa}\|_2^2)^{1/4})$。
积分时 $s^{-1/2}$ 在 $L^{4/3}$ 中的范数为 $O(l^{1/4})$。结合 $V_s=d z_a+d_a z$ 和 (4)，得到
$$
 W=1+\|R_a\|_\infty^2+\|V_a\|_\infty^2+\|V_\tau\|_\infty,\qquad
                         \int_0^l W\,d\tau\le C l^{1/4}.               \tag{5}
$$

## 4　比较时允许原解的 $r$ 任意大

置 $u=r-R,\ \psi=\theta-V,\ p=\theta_a,\ P=V_a,\ q=p-P$。在右端使提升相同。$\psi$ 是实值周期函数。记
$$
 \begin{split}
 \phi(u)&=\sqrt{1+u^2}-1,\quad
 A=\int\phi(u)\,da,\qquad B_0=\tfrac12\int r\psi^2\,da,\\
 I&=\int \phi''(u)D(r)u_a^2\,da,\qquad J=\int G(r)q^2\,da .
 \end{split}
$$
下文省略的空间积分均用 $da$。有
$$
 \begin{aligned}
 A'&\le-\tfrac12 I+C_0J+CW(A+B_0),\\
 B_0'&\ge \tfrac12 J-\varepsilon I-C_\varepsilon W(A+B_0)            \tag{6}
 \end{aligned}
$$
对任意固定的小 $\varepsilon>0$ 成立。这里的 $C_0$ 与 $\varepsilon$ 无关。特别要点是 $A$ 在大偏差时只按一次幂增长。

由 (1) 直接得到
$$
 A'=-I-\int\phi'' u_a(D(r)-D(R))R_a-\int\phi' u
                 +\int\phi'(G(r)p^2-G(R)P^2).
$$
在 $r\ge m,\ m/2\le R\le C$ 上，
$$
 \phi''\frac{|D(r)-D(R)|^2}{D(r)}
      +|\phi'|^2G(r)+|\phi'||G(r)-G(R)|\le C\phi(u).
$$
在 $|u|\le1$ 用平方界，在 $|u|\ge1$ 用 $\phi''=(1+u^2)^{-3/2}$ 和 $\phi(u)\ge c_2 |u|$ 即可。用 $p=P+q$ 展开并配方得到 (6) 首式。

对 $B_0$ 的第一项分部积分，$r_a\psi p$ 的两个项相消，得到
$$
 \begin{split}
 B_0'&=-B_0+\tfrac12\int G(r)\psi^2p^2+J+\mathcal E,\\
 \mathcal E&=\int [D(r)(r\psi)_aP-r\psi V_\tau].
 \end{split}
$$
选光滑截断 $\chi=\chi(u)$，等于一于 $|u|\le1$，等于零于 $|u|\ge2$，值域在 $[0,1]$ 内。乘 $\chi$ 的那部分用 $V_\tau=-(D(R)P)_a$ 得到
$$
       \int \chi(D(r)-D(R))(r\psi)_aP
                      -\int\chi' u_a r\psi D(R)P .
$$
该处 $r$ 有上下界，$\phi''$ 正且有下界，$(r\psi)_a=(u_a+R_a)\psi+r q$，$|D(r)-D(R)|\le C|u|$。故这部分的绝对值至多
$\varepsilon I/2+J/4+C_\varepsilon W(A+B_0)$。

乘 $1-\chi$ 的那部分保留 $V_\tau$，此时 $r\le C\phi$，$D(r)/\phi''\le C r$，且 $G(r)\le C\phi$。用
$$
 |D(r)u_a\psi P|\le
      \tfrac{\varepsilon}2\phi''D(r)u_a^2+C_\varepsilon r\psi^2P^2,\qquad
 |G(r)qP|\le G(r)q^2/4+C\phi P^2
$$
及 $r|\psi|\le C(\phi+r\psi^2)$，这一部分有同样的界。合并得到 (6)。测试均可在上述函数空间作，原解在单个紧时间段光滑，比较解在 $C H^1$ 且有 $L^2$ 的时间导数。

将第一式从左端积分，第二式从右端反向积分。用 $A(0)=B_0(l)=0$ 以及非负性，分别得到
$$
 \sup A+\tfrac12\int I\le 2 C_0\int J+2C\int W(A+B_0),\qquad
 \sup B_0+\tfrac12\int J\le 2\varepsilon\int I+2C_\varepsilon\int W(A+B_0).
$$
先把第二式乘以 $4C_0+2$ 再相加，取足够小的 $\varepsilon$ 吸收 $\int I$。由 (5) 再缩小 $l_*$，右端的剩余项也能吸收。故 $A=B_0=0$，所给的光滑解等于第 2 节构造的解，(2) 得证。

这个估计不要求 $p$ 有固定符号。它在[半径判据](Radius.zh.md)中的用途是把一列时间段上大多数切片的控制推广到内部每个时刻。若原始流在尺度极限中产生应力零点，这里要求的光滑正应力方程未必跨越该点成立。
