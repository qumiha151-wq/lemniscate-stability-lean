# 凸包外、空洞内和任意中心的比较

[共同的应力比较原理](Pressure.zh.md) · [无条件位移](EmptyBall.zh.md) · [高能应力](FreePeak.zh.md) · [光滑相位方程](Heat.zh.md)

沿用[比较原理 (1)](Pressure.zh.md)的无量纲时间 $t$、位置 $Z$、应力 $S$、最大应力 $H$、损失率 $D$。$c=3\gamma$。取 $L_0E_0\to\infty$，$t$ 在任一固定的有界区间内。以下误差均对曲线、转数和区间内的指定切片一致。允许只给定到终点的解。

在起始切片 $s$ 假设 $D(s)\le D_*<\infty$。取 $t>s$，记 $h=t-s$。对曲线上任意点 $z\in Z(t)$，写
$$
        d=\operatorname{dist}(z,Z(s)),\qquad
        d_c=\operatorname{dist}(z,\operatorname{conv} Z(s)).
$$
使用 $\sigma=S(t)$ 时要求终时 $D(t)\le D_* $，应力在给出 $z$ 的任一参数处计算。使用 $\sigma=0$ 时终时完全任意。常数 $D_*$ 可任取。

## 1　两个距离与一个平方和

对 $h$ 有固定正下界的情形有
$$
 \boxed{\begin{aligned}
        \sigma+\frac{d_c^2}{2ch}&\le H(s)+o(1),\\
        \sigma^2+\left(\frac{d^2}{2ch}-H(s)\right)_+^2
                           &\le H(s)^2+o(1).
 \end{aligned}}                                                       \tag{1}
$$
特别地，在不限制终时损失时，
$$
       d_c^2\le 2chH(s)+o(1),\qquad d^2\le4chH(s)+o(1).                \tag{2}
$$
(2) 也允许 $h\to0$，此时直接用[空球定理](EmptyBall.zh.md)。两条估计指向不同的几何情形。在初始凸包以内，$d_c=0$。若 $d^2$ 接近 $4chH(s)$，第二条仍能迫使终点应力趋于零，前提是终时损失有界且 $h$ 远离零。

另有对任意中心 $O$ 和起始年龄 $v>0$ 的估计
$$
 \sqrt{v+h}\,\sigma+\frac{|z-O|^2}{4c\sqrt{v+h}}
     \le\max_{Z(s)}\left(\sqrt v\,S(s)+
                            \frac{|Z(s)-O|^2}{4c\sqrt v}\right)+o(1). \tag{3}
$$
起始年龄和中心可以在允许范围的紧集内变化。这里无需 $h$ 有正下界。取 $v=s>0$ 后乘 $2\sqrt c$，即得到与[热方程](Heat.zh.md)相同的量
$$
       \rho+|Y|^2,\qquad \rho=2\sqrt{ct}\,S,\qquad
                        Y=(Z-O)/(\sqrt2\,(ct)^{1/4}).                 \tag{4}
$$
应力正下界、相位守恒和以后长度上界都不出现在 (1) 至 (3) 的假设中。

**证明。** 可在反例子列上令起点、终点、$H(s)$ 和所选位置收敛，初始像集也可取 Hausdorff 极限。用[比较原理 (2) 的第一式](Pressure.zh.md)，对任意固定向量 $\lambda$ 有
$$
 \sigma+\lambda\cdot z\le H(s)+\max_{Z(s)}\lambda\cdot Z+
                                      ch|\lambda|^2/2+o(1).
$$
对极限点与极限凸包最近点的差除以 $ch$ 取 $\lambda$，得到第一条。(3) 直接用比较原理的第二式，必要时先把右侧常数增加任意小的正量。

以下暂用 $H,d,\sigma,h$ 表示子列极限。令 $r=d^2/(4ch)$。若 $r>H$，存在 $0<A<1/(4ch)$ 及 $b>0$ 使 $A d^2-b>H$。取中心为所选位置的极限，比较原理的第三式在终点严格为负，矛盾。故 $r\le H$。

要把应力也带进来，用正的二次函数
$$
   f(u,Z)=\frac{A|Z-O|^2}{1-4cAu}+\frac{B}{\sqrt{1-4cAu}},
                      \qquad A\ge0,\quad B>0,\quad4cAh<1 .
$$
它满足[标量比较式 (4)](Pressure.zh.md)的等号。该稿第 3 节直接适用，无需截到正部。取 $O$ 等于所选位置的极限，令 $B$ 从上方趋于 $H-Ad^2\ge0$。在 $\sigma>0$ 时，正应力开弧上的收敛给出
$$
                  \sigma\le (H-r)/q+r q,\qquad
                 q=\sqrt{1-4cAh}\in(0,1].
$$
$\sigma=0$ 时这个上界自动成立。若 $r\le H/2$，取 $q=1$。若 $H/2<r<H$，取 $q=\sqrt{(H-r)/r}$。若 $r=H$，让 $q\downarrow0$。三种情形合起来正是 (1) 第二行。

## 2　完全不限制初始损失

取 $0<a<1$，写
$$
                       C(a)=\frac{\sqrt{1-a^4}}{a(1-a)} .
$$
任意终时 $t$、任意 $z\in Z(t)$ 均有
$$
 \begin{aligned}
        \operatorname{dist}(z,Z(0))
             &\le \frac{2c^{1/4}}{\sqrt\pi}\, C(a)\,t^{1/4}+o(1),\\
        \operatorname{dist}(z,\operatorname{conv}Z(0))
             &\le \frac{\sqrt2\,c^{1/4}}{\sqrt\pi}\, C(a)\,t^{1/4}+o(1).
 \end{aligned}                                                       \tag{5}
$$
可取 $a^3+a^2+a=1$ 的正根使这个几何级数常数最小。未断言 (5) 的最优性。此前[空球定理](EmptyBall.zh.md)给出无误差的 $Ct^{1/3}$，在很小的 $t$ 更有用。

只需在终时趋于固定正数的序列上证明。先固定有限个点 $a^{4j}t,\ 1\le j\le n$，在其各自半径 $\varepsilon$ 的时间窗内选取起点，使 $D\le1/\varepsilon$，因为 $\int D\le1$。用[最大应力上界](FreePeak.zh.md) $H(s)\le1/(\pi\sqrt{cs})+o(1)$ 和 (2) 逐段向前推。到集合的单向距离满足三角不等式。涉及凸包时还用到取凸包不增加到另一凸集的最大距离。先令初态能量乘积趋于无穷，再令 $\varepsilon\downarrow0$。第 $j$ 段在第一种距离下的上界为
$$
                \frac{2c^{1/4}}{\sqrt\pi}\,
                      \sqrt{1-a^4}\ a^{j-2}\,t^{1/4}.
$$
第二种距离另乘 $1/\sqrt2$。初时至最早的起点用 $C(a^{4n}t)^{1/3}$。令 $n\to\infty$ 得 (5)。这一极限次序只在取极限之后求几何级数。

换回物理量，(5) 的主项正比于 $(L_0E_0 t_{\rm phys})^{1/4}$，误差是 $o(L_0)$。这里的 $t_{\rm phys}E_0/L_0^3$ 仍局限在固定有界区间。对单条流的无限未来，仅凭 (5) 不能把误差沿时间求和，也不能凭点集大小估计反复经过同一片区域的次数。
