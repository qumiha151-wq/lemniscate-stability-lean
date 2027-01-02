# 用指数核计算窗口伸缩，恢复实际长度

[时间平均定理](TimeAverage.zh.md) · [应力与弧长](Average.zh.md) · [固定窗口](Defect.zh.md)

本文证明[时间平均定理 (1)](TimeAverage.zh.md)的第二式。难点是很长的近直线可以只贡献很小的总转角，直接从转角回到长度又会损失幂次。下面在一个随流运动的点读出两侧平均弯曲能，用其分数次幂与截断同时处理这些弧和高频振荡。

沿用上篇的 $u,f,S,Z,A,B,q,D,\tau$。积分在一圈上，卷积用实线上的核和周期延拓，$\dot{\ }$ 为材料时间导数。定义
$$
 K(r)=e^{-|r|}/2,\qquad P=1+K*u^2,\quad F=K*f^2,\quad
 p=3/5,\qquad s=1-p=2/5 .
$$
这里 $P$ 表示平滑后的能量密度。给定充分大的常数 $H$，取非增的光滑截断 $\chi$，在 $[0,1]$ 为一，在 $[2,\infty)$ 为零，写
$$
 \Psi(t)=t^p\chi(t/H),\qquad Y=\int\Psi(P).
$$
在求导时 $H$ 固定。核心估计为
$$
 \boxed{\quad q\le C(Y+A/H),\qquad
  \dot Y+cY\le C\big[B+H^{-s}D+H^{p+2}\log H\, Z\big].\quad}      \tag{1}
$$
所有常数独立于 $H$ 和周期。第一式由 $P\le 3+2K*d$ 和 $\int d\le A$ 立即得到。下文证明第二式。

## 1　伸缩项的准确公式

对标量 $g$ 写 $g_\pm(y)=\int_0^\infty e^{-r}g(y\pm r)\,dr$。令
$$
 P_\pm=1+(u^2)_\pm=P\pm P',\quad
 W=K*\Psi'(P),\qquad W_\pm=(\Psi'(P))_\pm=W\pm W'.
$$
空间导数用撇号，在 $\Psi$ 上撇号表示普通导数。由
$P''=P-1-u^2,\ W''=W-\Psi'(P)$，有 $|P'|\le P-1$。令
$$
 C_0=\Psi(P)-\tfrac12\big((P_+-1)W_-+(P_--1)W_+\big)
     =\Psi(P)-(P-1)W+P'W'.
$$
则有恒等式
$$
 \dot Y=\int \big[C_0(uf-1)+W(u^2-f^2)
                         -4W'u'f-2W''uf\big].                       \tag{2}
$$
事实上，$v=uf-1$ 是弧长元的相对变化率，
$$
       (u^2\,dx)^{\displaystyle\cdot}
            =(u^2-f^2+(2u'f-2uf')')\,dx .
$$
弯曲能的通量分部积分两次给 (2) 最后两项。准确地说，
$
 W(2u''f-2uf'')+4W'u'f+2W''uf
              =[W(2u'f-2uf')+2W'uf]' .
$
若两端为 $x<z$，核对距离求导后出现 $-K(z-x)\int_x^z v$。在中间点 $y$ 换序，$e^{-(z-x)}=e^{-(z-y)}e^{-(y-x)}$，立刻得到 $C_0$ 中的交叉乘积。无穷远处的边界项因指数衰减消失。在零点核的一阶导数有跳跃，$W''$ 中的 $-\Psi'(P)$ 已计入这项。

为了在 (2) 中保留负平方，下面所有估计均使用同一量
$$
 X=\int_{P\le H} P^{-s}F,\qquad
 \mathcal R=B+H^{-s}\int (u^2+f^2)+H^{p+2}\log H\, Z .
$$
称一项为可吸收误差，如果对每个 $\epsilon>0$，其绝对值至多
$\epsilon(X+q)+C_\epsilon\mathcal R$。只使用有限个这样的项。常数可以依赖固定截断。下文 $C$ 表示普通常数，与函数 $C_0$ 不同。

## 2　低于截断时的两个严格常数

存在绝对常数 $0<\lambda<1/4$，使在 $P\le\lambda H$ 时，取 $b=47/100$ 有
$$
 \begin{gathered}
   W\ge bP^{-s},\qquad PW-P'W'\ge bP^p,\qquad
   P^{-s}\le C_0\le(1-b)P^p+P^{-s},\\
   |W|+|W'|+|W''|\le C P^{-s}.                                    \tag{3}
 \end{gathered}
$$
证明先将 $\Psi'(t)$ 换成 $p t^{-s}$。令 $a=P'(y)/P(y)$，因为 $P''\le P$，
$$
 P(y\pm r)\le P(y)(\cosh r\pm a\sinh r),\qquad r\ge0 .
$$
在两边取负幂，以 $1/2,1/2$ 平均，用凸性给出 $W$ 的下界。以 $(1-a)/2,(1+a)/2$ 平均，右端的底数变为 $\cosh r-a^2\sinh r\le\cosh r$，给出 $(PW-P'W')/P$ 的同一下界。共同系数至少为
$$
 p\int_0^\infty e^{-r}(\cosh r)^{-s}dr
  \ge p\exp[-s(\pi/2-1)]>0.476 .
$$
这里 $\int e^{-r}\log\cosh r\,dr$ 在正半轴上分部积分后是
$\int_0^1(1-z^2)/(1+z^2)\,dz$。数值下界可用 $\pi<22/7$ 和 $e^{-t}\ge1-t+t^2/2-t^3/6$。

恢复截断只在 $P(y\pm r)\ge H$ 时有误差，此时 $r\ge\log(H/P(y))$，每侧积分误差至多 $C H^{-s}P(y)/H$。先选 $\lambda$ 充分小即可保留 $b$。另一方面 $P(y\pm r)\ge P(y)e^{-r}$ 且 $\Psi'(t)\le p t^{-s}$，故 $W_\pm\le P^{-s}$，绝对值至多 $C P^{-s}$。代回 $C_0$ 的两个表示式就得到 (3)。后面用到的严格余量为
$$
                  (1-b)^2=0.2809<0.282=bp .                       \tag{4}
$$

## 3　单个时刻的低应力估计

对任意固定 $l>0$ 记 $\Omega_l=\{P\le lH\}$，常数可依赖 $l$。我们需要
$$
 \int_{\Omega_l}P^{p+2}\le C_l(q+X+\mathcal R),                     \tag{5}
$$
以及下列均为可吸收误差的积分
$$
       \int_{\Omega_l}\big(P-1+u^2+u^4+|u'|^2\big).                 \tag{6}
$$

**三次幂。** 令 $r_0=10\log H$，取在 $[-r_0,r_0]$ 为一、在 $[-r_0-1,r_0+1]$ 外为零的光滑截断，前两阶导数一致有界。用它乘 $K$ 得 $K_0$，置 $U_0=K_0*u^2$。距变号点超过 $r_0+1$ 时曲率定号。用 $|K_0*u^3|\ge U_0^{3/2}$，把 $f=u^3+2u''$ 的两阶导数移到核上，有
$$
                U_0^3\le C(F+P+u^2).
$$
这里 $K_0''$ 由绝对值至多 $CK$ 的函数和原点的负单位质量组成。其余中心总长度至多 $C Z\log H$。把 $U_0^3$ 换为 $(P-1)^3$ 时，在 $\Omega_l$ 上，乘 $P^{-s}$ 的积分损失至多 $C_l H^{2-s}e^{-r_0}\int u^2$。又有
$$
 \int_{\Omega_l} P^{-s} F\le X+C_l H^{-s}\int f^2,\qquad
 \int_{\Omega_l}u^2\le\int_{\Omega_l}(P-1).
$$
第二式用 $P''=P-1-u^2$，在下水平集积分时外向导数非负。也可用光滑非增截断逼近。由 $P^{p+2}\le C(1+P^{-s}(P-1)^3)$，将低次幂以任意小系数吸收，得到 (5)。

**低次幂。** 下式在每个输入点成立
$$
     S(y)\le C\big(P(y)+\sqrt{F(y)}\big).                            \tag{7}
$$
在 $[y-1,y+1]$ 上应力的振幅至多 $C\sqrt{F(y)}$。若最小值不到最大值的一半即得估计。否则记最大值为 $J$，积分
$(2uu')'=(S^2-3u^4)/2+uf$，端点项至多 $CJ^{3/2}$，得到
$J^2\le C(J^{3/2}+JP(y)+\sqrt{JF(y)})$，也推出 (7)。同一上界适用于 $y$ 的单位邻域内的最大应力。

把 $u^4$ 在单位邻域内平均，用 (7)、$\int_{y-1}^{y+1}u^2\le C P(y)$ 和 $|(\log P)'|\le1$，得
$$
  \int_{\Omega_l}u^4
       \le C\int_{\Omega_{\mathrm e l}}\big(P^2+P\sqrt F\big),
               \qquad \mathrm e=\exp(1).
$$
$P\sqrt F\le\delta P^{-s}F+C_\delta P^{2+s}$，关键是 $2+s<p+2$。由 (5)，右边至多 $\epsilon(X+q)+C_{\epsilon,l}\mathcal R+C_{\epsilon,l}q$。此处最后一项还要去掉。把积分按 $P>M$ 和 $P\le M$ 分开，先取 $\delta$ 小、$M$ 大，则前者已满足 (6) 的要求。在 $P\le M$ 时保留原来的平均 $\int u^2$，用 (7) 得
$$
  C(M+\sqrt F)(P-1)\le\delta P^{-s}F+C_{\delta,M}(P-1).
$$
对这个固定的 $M$，
$$
 \int_{P\le M}(P-1)\le \int_{\Omega_1} u^2+C M H^{-1}\int u^2.
$$
因为在卷积中 $P(x)\le M,\ P(y)>H$ 时距离至少 $\log(H/M)$。而 $\int_{\Omega_1}u^2\le\eta\int_{\Omega_1}u^4+C_\eta B$，先前含 $Cq$ 的粗界已足以使它成为可吸收误差。对每个固定 $l$ 的 $u^2$ 用同一粗界，$P-1$ 的高值部分用 (5)，便得 (6) 中前三项。

为处理 $|u'|^2$，取光滑 $0\le w\le1$，在 $\Omega_l$ 为一，支撑于 $\Omega_{2l}$，$|w'|^2\le Cw$。可用 $P/(lH)$ 的光滑截断平方。分部积分和 $2u''=f-u^3$ 给
$$
       \int w|u'|^2\le C\int_{\Omega_{2l}}(u^4+u^2+|uf|).
$$
最后一项用 $\delta\int_{\Omega_{2l}}P^{-s}f^2+C_\delta\int_{\Omega_{2l}}P^s u^2$。第一项中的加权积分至多 $C_l(X+\mathcal R)$，因为每个输入点的单位邻域都在 $\Omega_{2\mathrm e l}$，且 $P$ 可比。第二个积分用 $P''=P-1-u^2$ 在下水平集分部积分，得到
$$
 \int_{\Omega_{2l}}P^s u^2
   \le \int_{\Omega_{2l}} \big[P^s(P-1)+sP^{s-1}(P')^2\big].
$$
它在 $P$ 有界处由已证的 $P-1$ 控制，在 $P$ 大处由 (5) 吸收，因 $|P'|\le P-1$。这样 (6) 全部成立。相同的分部积分也表明 $\int_{\Omega_l}P u^2$ 是可吸收误差。

## 4　在低区保留系数一

这里证明
$$
          \int_{\Omega_\lambda}P^{p+1}u^2
                  \le X+\text{可吸收误差}.                         \tag{8}
$$
先在下水平集上积分 $P^{p+1}(P-1-P'')$，得到上界
$$
       \int_{\Omega_\lambda}
             [P^{p+1}(P-1)+(p+1)P^p(P')^2].
$$
由于 $p+1<3$，该式至多为
$$
 \int_{\Omega_\lambda}
     \frac{P^{-s}}2\big[(P_+-1)^3+(P_--1)^3\big]
                     +\text{可吸收误差}.
$$
这用到了 $P_\pm-1=P-1\pm P'$，两表达式相减后正部至多 $C P^p(P-1)$，由 (5)、(6) 即够。

现在分别在两个半轴上用第 3 节的同一截断乘 $e^{-r}$，每侧总质量至多一。尾项和靠近变号点的费用与证明 (5) 时相同。其余中心用单一符号和 Jensen 不等式，每侧截断后 $u^2$ 积分的立方不超过相应 $u^3$ 积分的平方。把 $u^3=f-2u''$ 代入，平方用系数 $1+\delta$ 乘该侧 $f$ 积分的平方，加上 $C_\delta$ 乘该侧 $u''$ 积分的平方。后一项分部积分两次，至多为 $C_\delta(|u'|^2+u^2+P-1)$，由 (6) 控制。前一项对两侧平均后至多 $(1+\delta)F$，再令 $\delta$ 任意小就得到 (8) 所指的不等式。分开读两侧给出系数 $3$，足以补偿分部积分时产生的 $p+1$。

在 $\Omega_\lambda$ 上，(2) 中 $W u^2$ 和含 $W',W''$ 的项都是可吸收误差，用 (3)、(6) 与 $\int_{\Omega_\lambda}P^{-s}f^2\le C(X+\mathcal R)$。由 $C_0\ge P^{-s}$，$-C_0$ 的积分至多 $-|\Omega_\lambda|$ 加可吸收误差。整个周期上的负平方项满足
$$
       -\int W f^2=-\int\Psi'(P)F\le -pX+C H^{-s}\int f^2 .
$$
最后用 (3)、(8) 和 Cauchy 不等式，
$$
\begin{aligned}
 \int_{\Omega_\lambda} C_0|uf|
 &\le (1-b)
 \left(\int_{\Omega_\lambda}P^{p+1}u^2
                 \int_{\Omega_\lambda} P^{-s} f^2\right)^{1/2}
                   +\text{可吸收误差}\\
 &\le (1-b)\sqrt{p/b}\ X+\text{可吸收误差}.
\end{aligned}
$$
第二行因为 $b\int_{\Omega_\lambda} P^{-s} f^2\le\int W f^2+C H^{-s}\int f^2\le pX+C H^{-s}\int f^2$。这里在高于 $\lambda H$ 处用 $|W|\le C P^{-s}$。由 (4)，在支付伸缩后仍有固定比例的负平方余量。

## 5　高区和远处的输入

记 $\mathcal F=\int f^2,\ J=H^2(\log H)^2$，$\lambda_0$ 表示任意固定正数。先证
$$
 \begin{aligned}
 |\{P>\lambda_0 H\}|&\le C(\log H\, Z+H^{-3}\mathcal F),\\
 \int_{\lambda_0 H<P\le J}u^2&\le C(H\log H\, Z+H^{-2}\mathcal F).
                                                                    \tag{9}
 \end{aligned}
$$
取 $h=\lambda_0 H/4$。在卷积中 $S<h$ 的部分不超过 $h$，$h\le S\le J$ 的部分用[计数 (4)](TimeAverage.zh.md)第二行和 Markov 不等式。对 $S>J$ 令 $g=u^2{\bf1}_{S>J}$，则
$$
 \int\sqrt{K*g}\le C\int \sup_{|z-y|\le1}\sqrt{g(z)}\,dy
                   \le C(Z+J^{-3/2}\mathcal F).
$$
第一步把实线分为单位间隔，对平方根用次可加性，再对中心积分。第二步设单位邻域上的最大应力为 $m>J$。若该邻域的最小应力至少 $m/2$，由中心处的 $\sqrt S$ 及计数 (4) 第一行控制。否则 $m^2\le C\int_{y-1}^{y+1} f^2$，用 $\sqrt m\le J^{-3/2}m^2$。以 $\sqrt H$ 的尺度用 Markov 不等式就证明了 (9) 第一行。证明第二行时，在 $S<h$ 处用第一行；在 $h\le S\le C_1 J$ 处直接用计数；在 $S>C_1J,\ P\le J$ 处由 (7) 得 $S\le C F/J$，其中 $C_1$ 固定且充分大。

在 $P>\lambda H$ 处，
$$
 |W|+|W'|+|W''|\le C H^p/P,\qquad
 |C_0|\le C H^p .
$$
若 $P>2H$，卷积的有效距离至少 $\log(P/(2H))$，在该距离之外用 $|\Psi'(P(y\pm r))|\le C P(y)^{-s} e^{sr}$ 积分即得。其余部分直接由原界得到。处理 $C_0 uf$ 还需要
$$
      \int_{P>\lambda H}C_0^2 u^2
            \le C H^{2p}\big(H\log H\, Z+H^{-2}\!\int (u^2+f^2)\big). \tag{10}
$$
$P\le J$ 的部分来自 (9)。对于 $P>J$，记到 $\{P\le2H\}$ 的距离为 $d_0$，允许为无穷。若 $d_0\ge4\log(P/H)$，同一卷积估计给
$$
        |C_0|\le C P^{1-s}e^{-p d_0}\le C H^p(H/P).
$$
在这部分的积分用
$\int_{P>J}(H/P)^2 u^2\le C H|\{P>\lambda H\}|$。确实，先在输入点的单位邻域对中心平均，用 $P$ 的局部可比性，再把 $u^2$ 在单位邻域平均即可。

最后在 $l\le P\le 2l,\ l=2^i J,\ i\ge0$ 上，若 $d_0<4\log(P/H)$，在下述尾项例外集之外有
$$
 P(y)^2\le C\log l
       \int_{|x-y|\le C\log l} f(x)^2\,dx .                         \tag{11}
$$
在邻近低点 $y_0$ 的单位邻域，$S(y_0)\le C(H+(\int_{y_0-1}^{y_0+1} f^2)^{1/2})$，这是 (7) 的局部证明。还需保证 $P(y)$ 的指数尾没有漏掉。将 $K*u^2$ 在距 $y$ 为 $10\log l$ 处截开，近部由 $S(y_0)$ 和 $|S'|\le |f|$ 控制。远部未必小于 $l/2$，因此先将远部超过 $l/2$ 的点单列。其长度至多 $C l^{-11}\int u^2$。在其余点上 (11) 成立。对单列的点，若 $S(y)\le C_2 l$，积分 $u^2$ 至多 $C l^{-10}\int u^2$。若 $S(y)>C_2 l$，由 (7) 得 $u^2\le C F/l$。这些费用都已包括在 (10) 的右端。在 (11) 成立的点，直接由 $S(y_0)$ 和应力变化界得 $u^2(y)\le C l^{-1}\log l\int_{|x-y|\le C\log l} f^2$。积分并对 $l$ 求和，用 $\sum_l (\log l)^2/l\le C H^{-2}$。这就证明了 (10)。

从而
$$
     \int_{P>\lambda H}|C_0 u f|
          \le H^{-s}\mathcal F+C H^s\int_{P>\lambda H} C_0^2u^2
          \le C\mathcal R .
$$
因为 $s+2p+1=p+2$ 且 $s+2p-2=-s$。含 $W',W''$ 的通量同样由 $C\mathcal R$ 控制。事实上 (7) 给
$$
 \int_{P>\lambda H}\frac{|u'|^2+u^2}{P^2}
       \le C\big(|\{P>\lambda H\}|+H^{-2}\mathcal F\big),
$$
再用 Young 不等式即可。$|C_0|$、$|W|u^2$ 和高区的长度由 (9) 和 $H^{-s}\int u^2$ 直接控制。负平方此前已在全周期计算。

## 6　积分并选择截断高度

由第 4、5 节，先取可吸收误差中的系数充分小，得到
$$
        \dot Y+c(q+X)\le C\mathcal R .
$$
由 (5) 知 $Y\le C(q+X+\mathcal R)$，而 $\int (u^2+f^2)\le C(q+D)$。先在左端保留一小部分 $Y$，再取 $H$ 充分大，便得 (1)。

现在只需在每个目标时间段 $[j,j+1]$ 选择一次 $H$，并从初时至目标时刻一直使用这个值。初值 $Y(0)\le q(0)+\int u(0)^2$。由[上篇 (3)](TimeAverage.zh.md)，减小 $b_j$ 中的指数衰减率，则对 $j\le T\le j+1$ 有
$$
  A(T)+\int_0^T e^{-c(T-v)}D(v)\,dv\le C b_j^{3/2},
       \qquad \int_0^T e^{-c(T-v)}Z(v)\,dv\le C b_j .
$$
第一项可以用两次几何求和，内层衰减率取大于外层定义 $b_j$ 的衰减率。$B$ 的相同加权积分至多 $CM_j$，由上篇的第一式。积分 (1) 后得到
$$
       q(T)\le C\big[M_j+H^{-2/5} b_j^{3/2}
                           +H^{13/5}\log H\,b_j\big] .
$$
取 $H$ 为固定充分大的常数与 $b_j^{1/6}/\log^{1/3}(2+b_j)$ 中的较大者，即得
$$
       q(T)\le C\big[M_j+b_j^{43/30}\log^{2/15}(2+b_j)\big].
$$
这也解释了两个不同的幂次。$10/7$ 来自累积转角，$43/30$ 只来自恢复某一时刻的长度。若要得到无条件对数上界，还需要控制沿同一条流出现的累计变号，或者直接控制增长中真正起作用的部分。
