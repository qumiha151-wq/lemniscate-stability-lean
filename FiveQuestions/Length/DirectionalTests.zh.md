# 有应力零点时的方向测试与加权导数估计

[相位不等式](ZeroStress.zh.md) · [收缩估计](Compression.zh.md)

本篇是空间引理。取一个周长为 $m$ 的圆，$m$ 有固定正下界和有限上界。$X$ 为平面值 BV 函数，$dX$ 是其空间分布导数。下面定义的量在所有这样的 $X$ 上都有意义，导数估计只在满足第 2 节应力条件的切片上使用。

## 1　有限尺度的变分问题

取固定 $\kappa>0$，令
$$
 G(v)=\frac{\sqrt v}{1+\kappa\sqrt v},\qquad
 B(l)=\sup_{v\ge0}\{G(v)-lv\},\quad l\ge0 .
$$
$G$ 严格凹且递增，$B$ 连续、递减，$B(0)=1/\kappa$。对 $v>0$ 有 $G(v)=\min_l (B(l)+lv)$，唯一极小点为 $l=G'(v)$。选 $\Lambda>G'(1/C)$，其中 $C$ 为下文的应力上界。固定惩罚系数 $\theta>0$。尺度 $h>0$ 取充分小，$\eta=h^4$。定义严格递增的奇函数
$$
                 \Psi(p)=p\sqrt{\max(|p|,\eta)}.
$$
取常数 $K>4\sqrt{\Lambda+1}$。用 $\operatorname{Lip}$ 表示关于弯曲能坐标 $x$ 的 Lipschitz 常数。取
$$
 \begin{split}
     &0\le l\le\Lambda,\qquad \operatorname{Lip}(l)\le1/h,\\
     &\mathcal A(l)=\{p:\ |p|\le l,\quad
                         \operatorname{Lip}(\Psi(p))\le K/h\},\\
     &T(l,X)=\frac14\int_0^{2\pi}
           \max_{p\in\mathcal A(l)}\int p\,e_\beta\cdot dX\,d\beta,\qquad
                                      e_\beta=(\cos\beta,\sin\beta),\\
     &\mathcal F_h(X,m)=\min_l\left\{\int[B(l)+\theta h^2(l')^2]dx
                                               +T(l,X)\right\}.        \tag{1}
 \end{split}
$$
取 $1/4$ 是因为 $\int_0^{2\pi}|e_\beta\cdot e|d\beta=4$ 对每个单位向量 $e$ 成立。$\eta$ 只用来保证在每个固定尺度下 $p$ 有统一的 Lipschitz 界 $K/(h\sqrt\eta)$。

**极值和连续性。** 两层极值都可达到。确实，允许函数族在一致拓扑下紧。若 $l$ 一致变化，原来的 $p$ 可用新的 $[-l,l]$ 逐点裁剪，因为 $\Psi(l)$ 本身的 Lipschitz 常数小于 $K/h$。故内层最大值连续，外层导数项下半连续。当 $X$ 在 $L^1$ 中连续且有一致的 BV 界时，配对对一致收敛的 $p$ 连续。也允许 $m$ 连续变化，此时把函数拉回单位圆。若新圆较短，把 $l$ 和 $\Psi(p)$ 都乘上新旧长度比，再把对应的 $p$ 用新 $l$ 裁剪。长度增加时直接沿用。故外层最小值连续，这里上半连续性用原极小点的上述改换，导数惩罚也连续变化。

每个方向的极大点允许多选，记所选为 $p_\beta$，取
$$
                   P(x)=\tfrac14\int_0^{2\pi} e_\beta p_\beta(x)d\beta .
$$
下文的估计对所有可测选择一致。若还要在极大点中最大化一个关于 $\beta,p$ 连续的第二目标，也能作可测选择。简述理由如下。极大点图在紧乘积中闭，限制到任意闭测试集后第二目标的最大值是上半连续函数，空集处置为负无穷。由与全图最大值相等的可测判据，可以逐级选取直径趋零的嵌套闭集，每层只需在有限闭覆盖中取首个满足判据的子集。其唯一极限就是所求选择。

## 2　空间结论

设 $W$ 绝对连续，$S=|W|\le C$，$\{S=0\}$ 零测，$\xi=W/S$，并设
$$
    X_x=\xi/S\quad(S>0),\qquad
    (dX)_{\rm sing}\text{ 支撑在 }\{S=0\},\qquad
    D=\int S |W'|^2dx<\infty .                                       \tag{2}
$$
本篇常数可依赖 $C,\Lambda,K,\kappa$、圆长范围和总变差上界。写
$$
          A=\sqrt S\,W,\qquad l_0=G'(1/S)=
                   \frac{S^{3/2}}{2(\sqrt S+\kappa)^2}.
$$
两者在 $S=0$ 处取零。$A$ 与 $l_0$ 在 $H^1$ 中，
$\int |A'|^2+\int |l_0'|^2\le C_1 D$。事实上 $|A|=S^{3/2}$，$l_0$ 是其 Lipschitz 函数。

**空间引理。** 对 (1) 的任何极小点 $l$ 和相应的任何 $P$，有
$$
 \begin{split}
 &\left|\mathcal F_h-\int G(1/S)\,dx\right|
                 \le C_\theta(h^2D+\eta),\\
 &\int (l')^2dx+\int S|P'|^2dx\le C_\theta(D+\eta/h^2),                \tag{3}\\
 & l\longrightarrow l_0\text{ 一致},\qquad
              P\longrightarrow l_0\xi\quad\text{在 }L^1 .
 \end{split}
$$
收敛针对固定切片，且与极值的选择无关。最后一个极限在 $S=0$ 取零。特别地，对 $\int |R|^2/S<\infty$ 的向量场，
$$
                   \int P'\cdot R\ \longrightarrow\
                         \int_{S>0}(l_0\xi)'\cdot R .                  \tag{4}
$$
这是由 (3) 的加权弱紧性与 $S>0$ 上的分布导数辨认得到的。

## 3　控制极小值和异常集合

令 $M(x)$ 为 $|A'|$ 的中心 Hardy–Littlewood 极大函数。用到
$\int M^2\le C_2 D$，以及 $|A(y)-A(x)|\le2 M(x)\operatorname{dist}(x,y)$。前者也可将数据作有限次周期延拓后使用直线上的 $L^2$ 极大不等式。

**上界。** 把 $l_0$ 换成最大的 $1/h$-Lipschitz 下界
$$
                l_*(x)=\inf_z(l_0(z)+\operatorname{dist}(x,z)/h).
$$
在 $M\le c_1/h$ 上有 $l_*=l_0$，其中 $c_1$ 固定且充分小。剩余集合长度至多 $C_3 h^2D$。故 $\int |l_*'|^2\le C_4D$，这里用到了两个绝对连续函数在相等集合上导数几乎处处相等。$l_*$ 在奇异部分为零。利用 $T(l_*,X)\le\int l_*/S$，加上 $B$ 的有界性，得到 (3) 首行的上界。

**下界。** 取固定 $H>1+B(0)+\sup_{0<S\le C} l_0/S$。下面对任意允许的 $l$ 证明
$$
   T(l,X)\ge\int\min(l/S,H)\,dx-C_5(h^2D+\eta).                       \tag{5}
$$
取 $a_*(x)$ 为 $H^{3/2}|A|$ 的最大 $K/h$-Lipschitz 下界，构造每个方向的测试
$$
 \Psi(p_\beta(x))=\operatorname{sign}(e_\beta\cdot A(x))
      \min\big\{\Psi(l(x)),\,a_*(x),\,
            (K/h)\operatorname{dist}(x,\{e_\beta\cdot A=0\})\big\}.
$$
空零集的距离取无穷。这个函数有规定的 Lipschitz 界，跨越符号变化时可经中间零点比较。它在奇异部分取零，配对在其余位置非负。

若 $M(x)\le c_2/h$ 且 $H S(x)\ge\eta$，则 $a_*(x)=\Psi(H S(x))$。取 $c_2$ 充分小。最后一个距离约束只有在距 $x$ 至多 $h H^{3/2}S(x)^{3/2}/K$ 内出现投影零点时才可能干扰。这迫使
$|e_\beta\cdot\xi(x)|\le C_6 h M(x)$。这组角度的测度至多 $C_7 h M(x)$，按投影绝对值再加一次权后，损失至多 $C_8 h^2 M(x)^2$，因为本来要测的值至多 $H$。排除的两类位置的总长度至多
$C_9 h^2D+(\eta/H)\int 1/S$。由总变差界即得 (5)。

现在
$$
      B(l)+\min(l/S,H)-G(1/S)\ge0 .
$$
当 $l>HS$ 时左边至少为一，其余情形等号只在 $l=l_0$ 成立。与上界比较，得到
$$
 \int\big[B(l)+\min(l/S,H)-G(1/S)\big]
        +\theta h^2\int |l'|^2\le C_\theta(h^2D+\eta) .               \tag{6}
$$
第一项按 $dx$ 积分。特别地，异常集合
$\mathcal B=\{l>HS\}$ 的长度也不超过右边。由 $H^1$ 紧性和 (6)，每个一致收敛子列的极限都在 $S>0$ 上等于 $l_0$，故在全圆上一致收敛到 $l_0$。

## 4　标量极大点的局部形状

以下先固定方向和任何一个极大点。在 $S>0,\ e_\beta\cdot W>0$ 的闭子区间 $[a,b]$ 上，必有
$$
      \Psi(p_\beta(y))=\min\{\Psi(l(y)),\,\Psi(p_\beta(a))+K(y-a)/h,\,
                                    \Psi(p_\beta(b))+K(b-y)/h\}.       \tag{7}
$$
等式右边是保持端点的最大可行函数。它至少为原函数，故也不违反下障碍。若严格改善一点，则严格改善方向目标，因为在该区间 $e_\beta\cdot X_x$ 严格为正。负号区间以 $-p_\beta$ 替代 $p_\beta$。由连续性，公式也可用到符号区间的两端。

由此对每个 $S(x)>0$ 的位置及几乎所有方向，当 $h$ 足够小时，$p_\beta(x)=l(x)\operatorname{sign}(e_\beta\cdot W(x))$。确实，在该点的一个固定小邻域里投影同号，(7) 两个倾斜直线项随 $h\downarrow0$ 变得任意大。积分后由有界收敛有 $P\to l_0\xi$ 在 $L^1$ 中成立。这里对任意的尺度序列与极大点选择均成立。

拆开 $p_\beta'$ 的两部分。在 $|p_\beta|=l$ 上其绝对值至多为 $|l'|$ 几乎处处，故这一部分对 (3) 的加权导数估计已经足够。记余下的导数为 $q_\beta=p_\beta'{\bf1}_{\{|p_\beta|<l\}}$。在一个长度为 $r$ 的投影同号区间内，其平方积分满足
$$
                       \int |q_\beta|^2\le C_K h^{-4/3}r^{1/3}.         \tag{8}
$$
这是因为 (7) 中除障碍外只有两条直线。$\Psi^{-1}$ 在非零自变量 $u$ 处的导数绝对值几乎处处至多为 $|u|^{-1/3}$，包括正则化的中央区间。对斜率 $\pm K/h$ 的每条直线作换元，用 $\int_I |u|^{-2/3}du\le C|I|^{1/3}$ 即得 (8)，即使直线只在零散的子集上起作用也成立。

## 5　把所有方向合在一起

取 $H_1>2H+20\sqrt C+1$，在第 1 节一开始就把 $K$ 取到还满足 $K>4H_1^{3/2}$。以下阈值与 $h$ 无关。对每个 $S(y)=s>0$ 的点，取最大半径 $r\le h s^{3/2}$ 使
$$
               \int_{10I}|A'|\le s^{3/2}/4 ,
$$
其中 $I$ 为中心 $y$、半径 $r$ 的区间，$10I$ 指同心十倍区间。取 $h$ 足够小使这些区间都可在圆上直接展开。半径存在且为正。由覆盖引理选出至多可数个两两不交的 $I$，其 $5I$ 盖住 $S>0$。在每个 $10I$ 上有 $s/2\le S\le 2s$，而方向总变差满足
$$
          V_I=\int_{10I}|\xi'|\le C_{10}s^{-3/2}\int_{10I}|A'|
                             \le C_{11}.
$$
在 $10I$ 上提升辐角，按一维换元或余面积公式，若 $N_\beta$ 计 $e_\beta\cdot\xi$ 在 $10I$ 内的零点数，则
$\int_0^{2\pi} N_\beta d\beta\le 2 V_I$。只需对几乎所有方向使用此式。因此由 (8)
$$
       \int_0^{2\pi}\int_{5I}|q_\beta|^2 dx\,d\beta
                      \le C_{12} h^{-4/3}r^{1/3}(1+V_I).              \tag{9}
$$
当只对有投影零点的方向积分时，右边的 $1+V_I$ 可以换成 $C V_I$，因为每个这样的方向至少计一次。

设 $Q_*=\frac14\int e_\beta q_\beta\,d\beta$。逐一估计以下三类区间，所有费用都记到互不相交的 $I$ 上。

1. 若 $r<h s^{3/2}$，半径选择式取等号，故在 $I$ 上 $M\ge c_3 s^{3/2}/r$。由 (9) 和角度上的 Cauchy 不等式，
   $$
          \int_{5I} S |Q_*|^2\le C s h^{-4/3}r^{1/3}
                   \le C s^3/r\le C'\int_I M^2 .
   $$
2. 若 $r=h s^{3/2}$，但 $10I$ 上某点 $l>H_1 s$，则在整个 $I$ 上 $l>2Hs$，因为 $\operatorname{Lip}(l)\le1/h$。于是 $I\subset\mathcal B$。由 (9) 有 $\int_{5I} S |Q_*|^2\le C |I|/h^2$，可用 (6) 求和。
3. 若 $r=h s^{3/2}$ 且 $10I$ 上 $l\le H_1s$，先看 $s\ge\eta$。在整个 $10I$ 上有 $\Psi(l)\le H_1^{3/2}s^{3/2}$。若该方向没有投影零点，由 (7) 及 $K$ 的选择，$5I$ 上只能取障碍，故 $q_\beta=0$。其余方向的测度至多 $2 V_I$，再在 (9) 中仅保留这些方向。两次使用角度的稀少性，得到
   $$
       \int_{5I} S |Q_*|^2 \le C s h^{-4/3}r^{1/3} V_I^2
           \le C\,\frac{r}{h^2}
                    \left(\frac{r}{s^{3/2}}\inf_I M\right)^2
           \le C'\int_I M^2 .
   $$
   若 $s<\eta$，直接用 (9) 得到 $C |I|/h^2$。这批区间的长度总和至多 $2\eta\int 1/S$。

求和，用 $\int M^2\le C D$、(6) 和总变差界，得 (3) 第二行，再按第 2 节说明得到 (4)。整个估计使用 $\int S|W'|^2$，没有使用 $\int\sqrt S|W'|^2$。

## 6　任意时钟切片的数值极限

即使没有 (2)，只要 $X$ 为 BV 函数，仍有
$$
                     \mathcal F_h(X,m)\longrightarrow
                              \int G_\Lambda(|X_x|)\,dx                        \tag{10}
$$
其中右边的 $X_x$ 指密度，并取
$G_\Lambda(v)=\min_{0\le l\le\Lambda}(B(l)+lv)$。在满足 (2) 的切片上它们相同，任意切片上最后令 $\Lambda\to\infty$ 即可。

上界先用固定的 Lipschitz 函数 $l$，再对它们取下确界。对 $dx+|dX|$ 作 $L^1$ 逼近，允许在绝对连续部分逐点取使 $G_\Lambda$ 达到的 $l$，在奇异部分取零，得到所需上界。这里连续函数在有限 Borel 测度的 $L^1$ 中稠密，连续函数可再由分段线性函数一致逼近并裁剪至 $[0,\Lambda]$。

下界对任何 $h$ 及其允许的 $l$ 进行。固定一个连续分段线性的平面向量场 $u_0$，$|u_0|\le1$。用方向不同的标量函数 $\varphi_\beta$，$|\varphi_\beta|\le1$，有统一的有限 Lipschitz 常数，令 $p_\beta=l\,\varphi_\beta$。当 $h$ 足够小时这是可行的，因为 $\Psi$ 在 $[-\Lambda,\Lambda]$ 的 Lipschitz 常数至多 $\tfrac32\sqrt{\Lambda+1}$。我们可以使 $\frac14\int e_\beta\varphi_\beta\,d\beta$ 任意逼近 $dX/d|dX|$ 于 $L^1(|dX|)$。例如先令 $u_0$ 在这个范数中逼近极分解的单位方向，再取 $\varphi_\beta$ 为 $M e_\beta\cdot u_0$ 裁剪到 $[-1,1]$ 的值，令 $M$ 充分大。等价地先固定大 $M$ 再逼近单位方向，误差由固定 $M$ 的 Lipschitz 界控制。因而 $T(l,X)\ge\int l\,d|dX|-o(1)$，误差对 $l$ 一致。逐点使用 $B(l)+l |X_x|\ge G_\Lambda(|X_x|)$ 即得下界。
