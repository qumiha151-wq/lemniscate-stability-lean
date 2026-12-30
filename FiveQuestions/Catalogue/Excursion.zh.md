# 走一次同宿轨道，椭圆的轴净转过多少

[整张图的极限](Envelope.zh.md) · [从角度增量到闭合曲线](ArcClosing.zh.md) · [任意角度路径](Arcs.zh.md)

本篇只讨论选定轴比 $t_*$ 附近。它是[镜面对称稿](../Mirror/README.zh.md)中轴角函数 $f$ 的唯一零点，且 $f'(t_*)\ne0$。在这一带，每一步小到指数阶的变化会累积许多步。下面计算一次从鞍点出发又回到同一鞍点的全过程。最后的净转角是**代数阶**，这使我们可以控制长轴转过的范围。

## 1　要计算的量

采用[一次返回](../Mirror/Passage.zh.md)、[横截交点](../Mirror/Crossing.zh.md)和[闭合稿](../Mirror/Closing.zh.md)的图表。为便于区分记号，$P$ 是快振子周期，$P_s(j)$ 表示鞍点。取充分大的偶数 $m$，
$$
 \varepsilon=1/(mP),\quad \omega=\sqrt{\gamma/3},\quad c=3\gamma,\quad
 e_*=\frac{2\omega}{\pi},\quad
 j(t)=\frac{\sqrt c\,e_* t}{1+t^2},\quad
 \kappa=\frac{2\pi}{P},\quad p'=\frac{\pi}{2\omega}.
$$
先取生成元 $a=1,b=0$。商去平面整体转动及快截面的选取后，慢半周映射为 $D$，三个变量为 $(x,e,j)$，其中 $x$ 取模 $2\pi$，$e,j$ 为修正作用量。取反演 $R_0(x,e,j)=(-x,e,j)$。必要时把 $x$ 移动 $\pi$，令鞍点在零，且横截交点稿中的正弦系数为正。写 $P_s(j)=(0,e_s(j),j)$。

用 $\mathcal L$ 表示每次返回的平面转角提升，它接近 $\pi$。沿闭合周期其和等于真正的总转角，沿不闭合的一段，扣除每步的 $\pi$ 以后，记录的是平移图表中整体轴角的增量。它与实际局部椭圆的长轴方向相差端点的修正，详见第 2 节。令 $\ell_m(j)=\mathcal L(P_s(j))$。在 $t_*$ 的固定小邻域中，闭合稿 (1) 给出
$$
      \ell_m(j(t))=\pi+\pi P^2\varepsilon^2(f(t)+O(\varepsilon))
                                                               \tag{1}
$$
在一阶导数意义下成立。故有唯一 $j_m\to j(t_*)$ 满足 $\ell_m(j_m)=\pi$，$|\ell_m'(j_m)|\asymp\varepsilon^2$。

取横截交点稿中的正支同宿交点 $H(j)$，它是从 $P_s(j)$ 出发的不稳定支第一次遇到 $x=\pi$ 的点。令 $Y_i(j)=D^iH(j)$，$i\in\mathbb Z$。两尾都趋于同一个 $P_s(j)$，$Y_{-i}=R_0Y_i$。本篇包括交点处的两个二维面相切的情形。定义
$$
 \begin{split}
    d_m(j)&=\sum_{i\in\mathbb Z}
                       [\mathcal L(Y_i(j))-\ell_m(j)],\\
    V_m(j)&=\sum_{i\in\mathbb Z}
                       |\mathcal L(Y_i(j))-\ell_m(j)|.
 \end{split}                                                         \tag{2}
$$
固定 $m$ 后两级数局部一致收敛，第一个关于 $j$ 实解析。事实上在小复邻域内，不稳定尾和反演后的稳定尾均按几何级数收敛，有限中央段解析。变更轴角坐标若只在每步加一个周期函数的首末差，$d_m$ 不变。总变差 $V_m$ 以下采用上述正则平移图表。

**命题。** 对所有充分大的偶数 $m$，
$$
          |d_m(j_m)|\asymp\varepsilon^{5/2},\qquad
                      V_m(j_m)=O(\varepsilon^{5/2}).                  \tag{3}
$$
第一式尤其排除了整次往返的完全抵消。

## 2　轴角的非零频率要比摆的步长更小

写 $r_m=r(e_*,j_m)>0$ 为一次返回稿 (2) 的临界高度，$\mu_m=\exp(-\kappa r_m/\varepsilon)$。在 $(e_*,j_m)$ 附近一个与 $m$ 无关的小实邻域，轴角可写为
$$
 \mathcal L(x,e,j)=\pi+L(e,j)+B(x,e,j),
 \qquad \|L\|_{C^2}\le C\varepsilon^2,\quad
                 \|B\|_{C^1}\le C\varepsilon^2\mu_m^{\,2/3}.          \tag{4}
$$
解释这里的指数。用一次返回稿的 $s=\varepsilon x/\kappa$，在两端截面同时作整体轴角的平移图表。对角度使用与该稿第 2 节末相同的两阶零均值修正。修正量对慢时间的导数为 $O(\varepsilon^2)$，一个快周期内增量为 $O(\varepsilon^3)$。因此从修正量到精确平移图表的误差是 $O(\varepsilon^2)$，如该稿第 1 节的局部图表构造。可取关于转动等变的图表，因为转动在角坐标中只加常数，在其余坐标中不起作用。平移图表引理施于角增量的周期无关部分时是相同的加性坐标方程，也可在平面转动群上平均近恒等的校正以保证等变性。角度取 $\pi$ 邻域中的同一提升。

在 $|\operatorname{Im}s|\le 3r_m/4$ 及实部近零的竖条，平均路径在一整步上与两个复临界值保持固定正距离。先取 $t_*$ 固定邻域，再对 $e,j$ 取足够小的固定复邻域即可。这是因为 $r_m$ 有正下界，路径的平均时间为 $s+h-p(e)/2$，$0\le h\le1$。用[正则区的估计](../Mirror/Passage.zh.md)便得 $\mathcal L-\pi=O(\varepsilon^2)$ 在该复域上一致成立。若使用该稿第 2 节的相位 $X=x+y/2$，只需把带宽略微缩小以容纳参数的小复变化，仍可保留 $2r_m/3$ 以上的宽度。角增量由快返回与慢半周迭代的交换性精确地以 $\Delta=P\varepsilon$ 为 $s$ 周期。取常数 Fourier 项为 $L$，其余各项平移积分路径并求和，在较小实邻域用 Cauchy 估计即得 (4)。这一步只进入临界高度的固定比例，不涉及跨越临界点。

本地几何上，用 $Y=X_{\rm plane}\sqrt\varepsilon$ 和 $\Pi=\sqrt{\varepsilon|S|}\,S/|S|$。平均长轴的方向可由 $\arg(c\Pi^2+Y^2)/2$ 模 $\pi$ 读出。图表角度与它相差 $O(\varepsilon)$，这是两阶修正和局部平移校正直接给出的。沿一个慢半周，正则平均亦使这个方向的变化只有 $O(\varepsilon)$。比较任意长时间的**累积**轴角时，只在两端作此修正，中间步的首末差全都抵消。

由 $e_s(j)-e_*=O(\varepsilon^2),\ e_s'(j)=O(\varepsilon^2)$，(1) 和 (4) 还给出
$$
      L_j(e_s(j_m),j_m)=\ell_m'(j_m)+O(\varepsilon^4).                \tag{5}
$$


## 3　沿整个同宿轨道求和

本节只看 $j=j_m$ 的同宿轨道，记 $Y_i=(x_i,e_i,j_i)$，$t_m$ 由 $j(t_m)=j_m$ 定义。按[横截交点稿的式 (1) 至 (3)](../Mirror/Crossing.zh.md)取摆的步长 $h=\sqrt{a_m(t_m)}$，本节 $h$ 不表示慢时间。记 $Q_m$ 为一次返回稿的 $B_j=j'-j$ 在 $e_*,j_m$ 处的首正弦系数，变量为 $X=x+y/2$，已包含把鞍点移至零所用的同一相位平移。于是
$$
        h^2\asymp\mu_m/\sqrt\varepsilon,\qquad
              |Q_m|\asymp\mu_m,\qquad
                   |Q_m|/h^2\asymp\sqrt\varepsilon .                 \tag{6}
$$
用 $y=\kappa(1-p(e))/\varepsilon$，$p(e)=p'e$，取
$$
        j=j_m+(\varepsilon/t_m^2) z,\qquad
        y=y_c(j)+h V ,
$$
$y_c$ 是该稿式 (2) 的零频校正，$\|y_c\|_{C^1}=O(\varepsilon)$。记鞍点坐标为 $(0,V_s,0)$，$V_s=o(1)$。

沿同宿轨道，以 $ih$ 为时间，$(x_i,V_i,z_i)$ 在有界时间区间上一致趋于
$$
       \big(x(\tau),V(\tau),0\big)
          =\left(4\arctan e^\tau,\ 2/\cosh\tau,\ 0\right).
$$
在两尾还一致有
$$
       \operatorname{dist}(x_i,2\pi\mathbb Z)+
                       |V_i-V_s|+|z_i|\le C e^{-c_1 h|i|}.            \tag{7}
$$
为核对一致性，用横截交点稿第 2 节的 $k=\lfloor1/h\rfloor$。用 $D^k$ 取局部不稳定支，其不稳定乘子趋于 $\exp(1)$，压缩构造中的权 $\rho>1$ 可固定。中央交点经固定次 $D^{-k}$ 落入这个局部图表，因为极限摆的轨道如此，且第一次过 $x=\pi$ 横截。再向后每 $k$ 步得到 $C\rho^{-1}$ 类型的几何衰减，确切地说向后 $l$ 组为 $C\rho^{-l}$。中间不足 $k$ 步的导数由每步 $1+O(h)$ 控制。反演给出另一尾。这就证明了 (7)。中央段的极限由同一局部弧收敛和有限时间的离散方程收敛得到，$\tau=0$ 的位置由 $x=\pi$ 固定。

再看
$$
           D_i=\frac{j_{i+1}-j_i}{Q_m}.
$$
在有界的 $ih$ 区间，$D_i\to\sin x(ih)$ 一致成立。理由是一次返回稿 (6) 至 (8) 的非零首项除以其在 $e_*,j_m$ 的正弦系数后，振幅之比趋一。这里
$e_i-e_*=O(\varepsilon^2+\varepsilon h)$，$j_i-j_m=o(\varepsilon)$ 在固定时间段一致成立，故指数中的变化为 $o(1)$，其余系数用去掉指数后的导数界。另有 $y_i=O(\varepsilon)+O(h)$。在鞍点附近的 $(x,V,z)$ 坐标中，$B_j/Q_m$ 及其一阶导数一致有界，直接在上述尺度的小复邻域用一次返回稿的相同估计即可。它在鞍点严格为零。因此
$$
                        |D_i|\le C e^{-c_1 h |i|}.
$$
这里两尾可以减少指数常数。由负无穷端起求和，
$$
     \frac{h}{Q_m}(j_i-j_m)=h\sum_{l<i}D_l
             \longrightarrow\int_{-\infty}^{ih}\sin x(\tau)d\tau
                       =V(ih)
$$
在任意有界 $ih$ 区间一致成立，左边的两尾均受 $C e^{-c_2 h|i|}$ 控制，正尾亦可用 $j_{-i}=j_i$。再作一次 Riemann 求和得
$$
 \begin{split}
     \sum_i (j_i-j_m)&=\frac{Q_m}{h^2}(2\pi+o(1)),&
     \sum_i |j_i-j_m|&=O(\sqrt\varepsilon),\\
     \sum_i |e_i-e_s(j_m)|&=O(\varepsilon),&
     \sum_i\operatorname{dist}(x_i,2\pi\mathbb Z)&=O(1/h).
 \end{split}                                                         \tag{8}
$$
其中 $2\pi$ 就是摆从 $0$ 到 $2\pi$ 所走的角度。第二行首式由 $e=e_*-\varepsilon y/(\kappa p')$ 以及 $y_c$ 的导数界得到。这两次求和解释了为什么每步只有指数大小的 $j$ 增量，最后留下的却是 $\sqrt\varepsilon$。

## 4　净偏转的主项

在鞍点处展开 (4)。由 (8)，$L_e$ 乘以能量偏差的总费用为 $O(\varepsilon^3)$。$L$ 的二阶项由 (8) 的绝对值和之平方乘 $O(\varepsilon^2)$ 控制，也为 $O(\varepsilon^3)$。$B$ 的差逐个用一阶导数界，费用为
$$
           O(\varepsilon^2\mu_m^{2/3}/h)=o(\varepsilon^3).
$$
故 (5) 给出
$$
     \boxed{\displaystyle
           d_m(j_m)=\ell_m'(j_m)\frac{Q_m}{h^2}(2\pi+o(1)) .}         \tag{9}
$$
由 (1)、(6) 得到 (3) 第一式，不取抵消而使用 (8) 的绝对值和就得到第二式。

这里相交角是否很小并未进入 (9)。下一步将需要横截性。即使横截行列式恰在 $j_m$ 为零，也可用相邻 $1/n$ 范围内的参数，在 $n$ 个慢半周内[精确闭合](ArcClosing.zh.md)。
