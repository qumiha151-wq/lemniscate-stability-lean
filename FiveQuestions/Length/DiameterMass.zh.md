# 从最强相位段到全部弯曲能

[应力比较](WeakPeak.zh.md) · [只用初值的极限](FreePeak.zh.md) · [原来的能量估计](Bending.zh.md) · [直径上的相位密度](Diameter.zh.md)

[应力比较稿](WeakPeak.zh.md)控制应力的递减重排。弯曲能对应于**应力的平方根**。两种估计不能直接互推，因为取平方根是凹运算。下面在同一个直径上证明较强的结论。证明将应力变低和方向转弯放在同一个变分问题中。后者使一条**闭合**曲线也能和一条**有端点**的直径比较。

## 1　定理

用上稿记号，$da=dx/\sqrt S$ 是相位，$P_0$ 为起点相位的上界，$T>0$ 为经过的物理时间，$c=3\gamma$。把 $v=\sqrt S$ 按相位递减重排成 $s$，补零到 $P_0$。令
$$
 y(u,T)=A\cos\theta,\qquad A=\frac{\sqrt{P_0/\pi}}{(cT)^{1/4}},
 \qquad u=\frac{4P_0}{\pi}\int_0^\theta \cos^2 w\,dw,\quad
                                         0\le\theta\le\pi/2.
$$
则
$$
 \boxed{\displaystyle
       \int_0^z s\,du\le\int_0^z y\,du\qquad(0\le z\le P_0).}          \tag{1}
$$
在整个区间取积分，得到极限弯曲能的显式界
$$
          m=\int v\,da\le \frac{8}{3\pi^{3/2}}
                              \frac{P_0^{3/2}}{(cT)^{1/4}}.           \tag{2}
$$
右侧同时控制所有弱极限。证明在相位减少、应力有零点时仍有效。对[只限制初值](FreePeak.zh.md)得到的极限，(1) 在有界损失的极限切片上成立，(2) 由 $m$ 的连续性和单调性延拓到每一张切片。

式 (1) 给出所有非减凸函数 $\Phi$、$\Phi(0)=0$ 的积分比较 $\int\Phi(v)\,da\le\int\Phi(y)\,du$。先对 $(v-b)_+$ 用
$\int(v-b)_+\,da=\max_z(\int_0^z s-bz)$，再作非负线性组合和分段线性逼近即可。更一般地，对每个 $z$ 有同样的前段比较，只需在上式把最大值限制在 $[0,z]$。取 $\Phi(v)=v^2$ 就得到上稿结论。

## 2　一个带有尾部条件的变分问题

以 $0\le h\le1$ **从最弱端向最强端**计数，定义
$$
 V(h)=\sin\theta,\qquad h=\frac4\pi\int_0^\theta\sin^2 w\,dw,\qquad
                   U=V^{5/2},\quad q=2/5 .
$$
设 $f$ 为非减、严格正的连续函数，$R=f^{5/2}\in H^1(0,1)$。要求
$$
                  \int_0^h f\ge\int_0^h V\quad (0\le h\le1).           \tag{3}
$$
则
$$
 \boxed{\displaystyle
      \int_0^1 R'^2+
               \frac{25\pi^2/8}{\int_0^1 R^{-2}}
                 \ \ge\ \int_0^1 U'^2=\frac{25\pi}{48}.}             \tag{4}
$$
这个断言在 $f(0)=0$ 时也成立，分式取零。下文只需要正的情形。上稿所用的全圆变分只限制总积分。若在这里也只看总积分，最优函数会是[能量稿第 2 节](Bending.zh.md)的另一条曲线。约束 (3) 说明当前最弱的一部分也能承载足够的弯曲能。

**直径的导数。** 在内部，
$$
 U'=\frac{5\pi}8\frac{\cos\theta}{\sqrt V},\qquad
 W=-U''\,U^{1-q}/q=\frac{25\pi^2}{128}(1+V^{-2}).
$$
所以 $W$ 非增。直接换元得到
$$
           \int_0^h U'^2=\frac{25\pi}{48}
                         \left[1-(1-V(h)^2)^{3/2}\right].             \tag{5}
$$
又 $V(h)/h^{1/3}$ 非增且至少为一。事实上
$h/V^3=(4/\pi)\int_0^1 w^2(1-V^2w^2)^{-1/2}dw$ 非减。由此
$$
      f(h)\ge h^{-1}\int_0^h V\ge\tfrac34 V(h).                        \tag{6}
$$

**角度项。** 记 $b=f(0)>0$。我们证明
$$
               \frac{25\pi^2/8}{\int R^{-2}}>\frac{33}5 b^2 .         \tag{7}
$$
若 $b\ge3/4$，仅用 $R^{-2}\le b^{-5}$ 即可。否则设 $a=4b/3<1$，将积分按 $V\le a$ 和 $V>a$ 分开。由 $h\le V^3$、(6) 及变量代换，
$$
 \begin{split}
     \int R^{-2}
     &\le a^3 b^{-5}+\frac4\pi(4/3)^5
                   \int_a^1\frac{v^{-3}}{\sqrt{1-v^2}}\,dv\\
     &\le (4/3)^3(1+3/\pi)b^{-2}.
 \end{split}
$$
这里最后的积分为 $\tfrac12(a^{-2}\sqrt{1-a^2}+\operatorname{arcosh}(1/a))$。用 $u\le\sinh u$ 得 $a^2\operatorname{arcosh}(1/a)\le a\sqrt{1-a^2}\le1/2$。常数比较用 $3.14<\pi<22/7$ 即得 (7)。当 $b\ge1/2$ 时，(7) 已大于 (5) 的总值。

**最弱端的代价。** 设 $0<b<1/2$，选 $V(t)=b$，令 $d=R(t)-b^{5/2}\ge0$。由 $R^q$ 的凹性，
$R-U\ge U^{1-q}(f-V)/q$。在 $[t,1]$ 展开平方、分部积分，再用 (3) 和 $W$ 非增，得
$$
 \begin{split}
 \int_t^1(R'^2-U'^2)
 &\ge -2U'(t)d+2\int_t^1 W(f-V)\\
 &\ge -2U'(t)d-2W(t)\int_0^t(f-V)\\
 &\ge -2U'(t)d-2W(t)t\left(\tfrac b4+q b^{-3/2}d\right).             \tag{8}
 \end{split}
$$
最后一行因 $f\le f(t)\le b+q b^{-3/2}d$ 且 $\int_0^t V\ge3tb/4$。在 $[0,t]$ 用 $\int R'^2\ge d^2/t$，对 $d$ 配方后，
$$
 \int_0^1(U'^2-R'^2)\le
      \int_0^t U'^2+\tfrac12 W(t)t b
                     +t\left(U'(t)+q b^{-3/2}W(t)t\right)^2.
$$
这里
$$
 \int_0^t U'^2\le\tfrac52 b^2,\qquad t\le\tfrac12 b^3,\qquad
            U'(t)\le2 b^{-1/2},\qquad W(t)\le\tfrac52 b^{-2}.
$$
第一项由 (5) 和 $1-(1-x)^{3/2}\le3x/2$ 得到。第二项由 $t/b^3\le4/(3\pi\sqrt{1-b^2})$ 得到。合计至多 $(25/4)b^2$，比 (7) 小。这就证明了 (4)。若 $f(0)=0$，对 $f_\delta=(R+\delta)^q$ 使用已证结论再令 $\delta\downarrow0$ 即可，因为 $R(h)\le\|R'\|_2\sqrt h$ 使分母发散。

## 3　弯曲能的下降率

取严格较大的相位周期 $P_*>P_0$ 来定义 $y$，只读出 $0\le u\le P_0$。在正年龄紧区间上，
$$
    J(\tau,b)=\int(v-b)_+\,da,\quad F(\tau,z)=\int_0^z s\,du,\quad
                       Y(z,T)=\int_0^z y\,du .
$$
这些符号在下文都指**平方根**，有 $F=\inf_{b\ge0}(J+zb)$。上稿 (5) 的推导只要求 $H(S)$ 非负、非减，在零附近消失，在已知上界之外可改成常数。取
$$
     H(S)=\frac{\phi(\sqrt S)}{\sqrt S},\qquad
     \phi(v)=\int_0^\infty (v-b)_+\psi(b)\,db
$$
即可，其中 $\psi$ 光滑、非负且紧支于正半轴。确实，每个 $(1-b/\sqrt S)_+$ 非减。将上稿 (5) 中的 $f(S)$ 换成 $\phi(\sqrt S)$ 并化简，得到
$$
 \left[\int\phi(v)\,da\right]_1^2
 \le-c\int_{\{\alpha>0\}}\!\alpha\int
       \left[v^4\phi''(v)v_a^2+
               \phi'(v)(2v^3 v_a^2+v^5|\xi_a|^2)\right]da\,d\tau.    \tag{9}
$$
时钟积分只在两端点之间进行。对每个固定 $b\ge0$ 作逼近，得 $J$ 不增，其下降量至少为右侧第二项在 $v>b$ 上的积分，取 $\phi'=1$。因而 $F$ 也不增。

在 $0<z<P(\tau)$ 内有分布不等式
$$
         F_\tau\le c\alpha\left(4s^4s_z-8\int_0^z s^3s_u^2\,du\right). \tag{10}
$$
具体按[上稿第 4 节](WeakPeak.zh.md)，正水平以上重排的导数平方积分乘四不超过原积分。把 (9) 的第一项对高度 $b$ 换元，得 $4b^4|s_u|(u_b)$。在 $s_z<0$ 处取 $b=s(z)$，在 $s_z=0$ 处用上方有理阈值逼近第二项，即得 (10)。$s^3s_z^2=(4/25)((s^{5/2})_z)^2$ 的时间可积性带权 $\alpha$，由 (9) 取零阈值得到。$F$ 在时间上的奇异导数非正。比较函数满足
$$
 Y_T=-\frac{Y}{4T}
       =c\left(4y^4 y_z-8\int_0^z y^3y_u^2\,du\right).                \tag{11}
$$
只须对 $z$ 求导，用 $y=A\cos\theta$ 和 $du/d\theta=(4P_*/\pi)\cos^2\theta$，两侧在零点均取零。

## 4　内部比较中多出的一项

记 $w=F-Y$，$\mathcal U=y^{5/2},\ \mathcal R=s^{5/2}$。本节 $z$ 仍从最强端开始。写
$$
     B(z)=-\mathcal U_{zz}\,\mathcal U^{1-q}/q
        =\frac{25\pi^2 A^4}{128 P_*^2}(1+(A/y)^2).
$$
$B$ 非负且非减，在所用区间上 $B,B'$ 均有界。与 (8) 相同的分部积分给出
$$
 \begin{split}
 \int_0^z(s^3s_u^2-y^3y_u^2)\,du
 &\ge \frac8{25}\left[\mathcal U_z(\mathcal R-\mathcal U)+
                                      \int_0^z B(s-y)\,du\right],\\
 \int_0^z B(s-y)\,du
 &=B(z)w(z)-\int_0^z B'(u)w(u)\,du .
 \end{split}                                                         \tag{12}
$$
这一次需要用到前面所有较强相位段的值。若 $w$ 此刻在 $z$ 取得正的最大值，则最后一行至少为 $B(0)w(z)$。为了处理弱解，需要把这点用于短时间内的局部比较。

令 $M_\epsilon=\max(0,\max_z(w-\epsilon z))$，在 $\tau_0$ 后长度 $h$ 的时钟段上，有 $w(\tau,u)\le M_\epsilon(\tau_0)+\epsilon u+C h$。合并 (10) 至 (12)，得到
$$
 w_\tau\le\alpha\left[
 \frac{4c}5\partial_z(s^5-y^5)+a w_z
 -\frac{64c}{25}B(z)w+
           \frac{64c}{25}\int_0^z B'(u)w(u)\,du\right].               \tag{13}
$$
$a$ 为 $-64c\mathcal U_z/25$ 乘以 $s,y$ 之间的 $5/2$ 次幂差商，有界。把最后一项的 $w(u)$ 换成上面的已知上界。于是
$$
     Q=M_\epsilon(\tau_0)+\epsilon z+\delta(z-z_c)^2+
                              C'(\epsilon+\delta+h)(\tau-\tau_0)
$$
是所得局部不等式的上解。事实上，最后两项合计至多为 $C'' h$，因为 $B'\ge0,\ u\le z$。导数项代入 $y+Q_z$ 后合计至多为 $C''(\epsilon+\delta)$。常数可在正年龄紧段上统一，$\epsilon,\delta$ 取充分小。主通量相减后为 $(s^5-(y+Q_z)^5)$，等于 $(w-Q)_z$ 乘一个正的有上下界系数，因为 $s\ge0$ 且 $y+Q_z$ 有正下界。故[上稿第 5 节](WeakPeak.zh.md)的空间卷积和正部能量比较完全适用。

现在取通常的可微时刻 $\tau_0$，$M_\epsilon>0$。若未来 $\tau_0+h$ 的最大点 $z_h$ 趋于内部点，取 $z_c=z_h$，固定小矩形的两条侧边由 $\delta$ 项保证。与上稿第 6 节相同，先让 $h\to0$，再让 $\delta\to0$ 得 $M_\epsilon'\le C'\epsilon$。

## 5　移动端点与闭合条件

若 $z_h\to P=P(\tau_0)$，此刻 $w-\epsilon z$ 在 $P$ 最大，有
$$
            \int_z^P s\ge\int_z^P y,\qquad 0\le z\le P .              \tag{14}
$$
假定是 $\alpha>0$ 的良好时刻，左斜率条件给出 $\min v\ge y(P)+\epsilon>0$。由闭合，方向的总变差至少为 $2\pi$。将 (9) 中第二项的空间耗散记为 $\mathcal D$。重排与柯西不等式给出
$$
 \mathcal D=\int(2v^3v_a^2+v^5|\xi_a|^2)\,da
 \ge\frac{32}{25}\left\{\int_0^P ((s^{5/2})_u)^2\,du+
                              \frac{25\pi^2/8}{\int_0^P s^{-5}du}\right\}.
                                                                         \tag{15}
$$

用周期 $P$ 和相同的年龄定义另一条直径的平方根 $y_P$，记其总积分为 $Y_P(P)$。令 $d=Y(P)/Y_P(P)\ge1$。有
$$
                  \int_z^P y\ge d\int_z^P y_P .
$$
因为 $y/y_P$ 非减。确实若 $g(x)=\cos\theta$，$x=(4/\pi)\int_0^\theta\cos^2 w\,dw$，则 $-(\log g)'=(\pi/4)\sin\theta/\cos^3\theta$ 非负非减，故 $g(u/P_*)/g(u/P)$ 非减。于是该比值的后段加权平均数至少等于全段的平均数。

由此 $f(h)=s(P(1-h))/(d A_P)$ 满足 (3)，$A_P=\sqrt{P/\pi}/(cT)^{1/4}$。把 (4) 代入 (15)，得到
$$
             \mathcal D\ge \frac{2\pi}{3}\frac{(d A_P)^5}{P}
                 = d^5\frac{Y_P(P)}{4cT}\ge\frac{Y(P)}{4cT}.         \tag{16}
$$
对几乎所有 $\epsilon$，在几乎所有这样的时刻都有 $\min v> y(P)+\epsilon$。这是固定时刻后至多排除一个 $\epsilon$ 的 Fubini 论证。由斜率余量 $P-z_h=O(h)$。在 $P$ 对 $Y+\epsilon z$ 取切线，$F(\tau_0+h,z_h)$ 用 $J(\tau_0+h,y(P)+\epsilon)+(y(P)+\epsilon)z_h$ 作上界。正如[上稿第 6 节](WeakPeak.zh.md)，可用小于 $\min v$ 的较高有理阈值读出 (9) 的整圈耗散。故由 (16)
$$
                    M_\epsilon'\le-c\alpha\mathcal D+
                                    \alpha Y(P)/(4T)\le0 .
$$
在 $\alpha=0$ 或 $M_\epsilon=0$ 的可微时刻，同样有 $M_\epsilon'\le0$。$M_\epsilon$ 减去一个线性函数后非增，所以积分导数上界有效。再令 $\epsilon\downarrow0$，即得 $\max(0,\max w)$ 非增。从稍晚的有界应力切片重计年龄，在小正年龄开始比较，最后让该切片趋于指定的起点，$P_*\downarrow P_0$。这证明了 (1)。
