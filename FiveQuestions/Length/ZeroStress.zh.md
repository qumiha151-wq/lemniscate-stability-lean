# 应力允许为零的相位不等式，去掉额外的加权耗散假设

[原项目 L4](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/Research/LongChords/PhaseThroughZeros.md) · [空间估计](DirectionalTests.zh.md) · [收缩时的估计](Compression.zh.md)

## 1　结论

考虑同一物理时间段 $[0,T]$ 上的光滑平面闭合自由弹性流。用 $s$ 表示弧长，$k$ 为曲率，$F=k_{ss}+k^3/2$，$E=\frac12\int k^2ds$。设 $K_j\to\infty$ 且有固定正常数 $c,C$，在整个时间段上
$$
  c\le L_j/K_j\le C,\qquad E_j/K_j^3\ge c,\qquad
  S_j=\left|(k_j^2/2)T_j+(k_j)_s N_j\right|/K_j^2\le C .             \tag{1}
$$
$T_j,N_j$ 为单位切向与左法向。这里不要求 $S_j$ 有正下界。

**定理。** 原项目 L4 的极限相位不等式，包括正截断下的定量耗散式 (19)，只需上面的 (1)。不需要原稿式 (2) 或 (9) 的额外小应力估计。特别地，对提取的同一子列，以原稿的时钟 $\tau$ 和归一化弯曲能坐标 $y$ 取极限，写 $X$ 为极限位置，$m$ 为极限弯曲能。若 $Z$ 是 $D_y X$ 的绝对连续部分的密度，则
$$
                  \mathcal P(\tau)=\int_{\mathbb R/\mathbb Z}
                             \sqrt{m(\tau)|Z|}\,dy
                    \quad\text{在整个时钟区间不增}.                    \tag{2}
$$
每个时刻用空间 BV 迹来定义这个量。应力趋零的区域可能在 $y$ 中压成一点，产生位置跳跃。结论包含这类情况。

这里去掉的是证明所需的一个假设。没有断言原序列的 $\int (F_j/K_j)^2/\sqrt{S_j}\,(ds/K_j)\,dt$ 一定有界。也没有从单个时间段的极限自动得到一条任意实际轨道在无限时间上的长度估计。

**证明思路。** 用弯曲能给空间参数计长。损失弯曲能相当于在这个参数圆上作长度收缩。留下的每份弯曲能在平面上有可积的速度。处理空间导数时，先把曲线投影到所有方向，每个方向用一个随位置变化的标量函数去测量投影长度。这些函数的三分之二次幂型限制使它们即使在应力很小且方向反复改变时也适用。这里用到的关键配对是
$$
    \int |R|^2/S<\infty,\qquad
    \int S|P_x|^2\ \text{一致有界}.
$$
$R$ 是去掉参数运输后的速度，$P$ 是方向测试的平均。旧的短弦估计会在弦两端靠近而中间绕远时多付一个应力的负幂。

## 2　从原曲线得到带损失的图测度

沿用[原 L4 稿第 1、2 节](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/Research/LongChords/PhaseThroughZeros.md)至式 (8) 的提取和辨认。这些步骤都只用 (1)。为避免引入其他计时常数，先在原来的 $y$ 圆上写出所需性质。

* $m$ 有正下界，有界且 Lipschitz，$m'=-d\le0$。实际时间的时钟导数 $\alpha\ge0$。$d+\alpha$ 为常数。$X$ 关于时钟连续取值于 $L^1_y$，各切片一致有界且总变差一致有界。
* 有非负损失测度 $\nu_\tau(dy)$，总质量 $d$。运输速度 $v=-q$ 有界，$m\,\partial_y v=d\,dy-\nu_\tau$。空间导数按分布理解。
* 在 $\alpha>0$ 的几乎所有切片上有连续应力向量 $W$，记 $S=|W|\le C$，$\xi=W/S$。以下用真正的弯曲能坐标 $x=m y$，圆周长为 $m$，$\nu_\tau$ 也推到此圆。$S=0$ 的集合零测，$W$ 绝对连续。在 $S>0$ 上
  $$
               X_x=\xi/S,\quad R=-3\alpha\gamma S W_x,\quad
               \nu_\tau\ge\alpha\gamma S
                    (\tfrac32 S_x^2+3 S^2|\xi_x|^2)\,dx.               \tag{3}
  $$
  这里 $\gamma$ 是快振子的半平方平均值，$D_x X$ 的奇异部分支撑在 $\{S=0\}$。在 $\alpha=0$ 时 $R=0$。因此 $R\in L^2(dx\,d\tau)$ 且对 $\alpha>0$ 的切片，
  $$
        D=\int S|W_x|^2dx,\qquad
        \alpha D\le C d,\qquad \int |R|^2/S\,dx=9\alpha^2\gamma^2 D.  \tag{4}
  $$
  在 $S=0$ 上约定该商为零。

再保留损失发生的平面位置标记。用 $z\in\mathbb R^2$ 表示平面位置，定义
$\mu_\tau=m\,dy\,\delta_{X(y,\tau)}(dz)$。存在非负测度 $\widetilde\nu_\tau$，投影到 $y$ 后为 $\nu_\tau$，使
$$
       \partial_\tau\mu+\partial_y(v\mu)+\operatorname{div}_z(R\mu)
                          =-\widetilde\nu .                            \tag{5}
$$
式 (5) 中 $R$ 按 $y$ 读出。它不要求定义在跳点上的 $vD_yX$。

为证明 (5)，把原稿式 (4) 代入 $\int m_j H(y,X_j,\tau)\,dy$ 的时间导数，$H$ 为光滑测试函数。运输项按 $y$ 分部积分，$m_j'$ 与 $m_j(q_j)_y$ 的常数部分抵消，剩下负的带标记损失和测试函数的运输导数。原稿中 $\epsilon\partial_y P_j$ 一项分部积分后由 $\epsilon\int (1+g_j)|P_j|dy=O(\epsilon)$ 控制，这个界由原稿第 4 节末尾的估计直接得到，不用 (9)。在 $R_j$ 一项使用原稿第 2 节末尾的测试延拓，因为 $H_z(y,X_j,\tau)$ 关于 $y$ 变差一致有界且强收敛于时空 $L^1$。$v_j$ 项由弱星收敛和 $H_y$ 的强收敛通过。固定空间标记后对损失测度取弱极限，时间边际有界，就得到 (5)。

## 3　追踪留下的弯曲能

固定 $a<b$。存在总质量 $m(b)$ 的连续路径测度，每个时刻的边际 $\beta_\tau$ 不超过 $\mu_\tau$，且 $\beta_b=\mu_b$。几乎每条路径绝对连续，满足
$$
                          \dot y=v(y,\tau),\qquad \dot z=R(y,\tau).      \tag{6}
$$

这里给出构造。所有位置留在一个固定圆盘内，故可在足够大的平坦环面上处理 $z$。对 (5) 的空间变量，用逼近恒等的严格正光滑卷积核 $\rho_i$ 同时卷积质量、通量和损失。把卷积的通量与损失除以卷积质量，分别得到速度与非负损失率。对固定 $i$，它们在空间上 Lipschitz，范数随时间可积，因为卷积质量有一致正下界。由常微分方程从终点沿平滑速度向后追踪全部终时质量。中间边际不超过相应的卷积质量。这一点也可直接由沿运动的雅可比公式看出，终时质量还要乘上从中间到终时的生存因子 $\exp(-\int\text{损失率})\le1$。

由 Jensen 不等式，这些路径的速度平方积分对路径测度的积分一致有界。用 Cauchy 不等式和紧性提取路径测度极限。边际不等式与终时等号逐时保留。为核对 (6)，用连续时空向量场 $B$ 在 $L^1(\mu_\tau\,d\tau)$ 中逼近 $(v,R)$。沿卷积后的路径，速度与 $B$ 之差的 $L^1$ 范数至多为上述逼近误差加上一个由 $B$ 的连续模控制的趋零项。对任意光滑空间函数，把沿路径的增量减去它的梯度与 $B$ 的配对积分，取绝对值再积分，便可先取路径极限再使逼近误差归零。使用可数稠密的时间端点和环面的正余弦坐标即得 (6)。

给 $y$ 取实提升，并同时允许所有整数平移。几乎每对路径在几乎所有时刻都取到 $v$ 的 Lebesgue 点，因为空间边际不超过 $m\,dy$。由 $m\partial_y v\le d\,dy$，在 $y_2>y_1$ 时有
$$
       (y_2-y_1)'\le(d/m)(y_2-y_1).
$$
故 $m(\tau)(y_2-y_1)_+$ 不增。反向也成立。同一周期内的路径保持顺序。在各时刻的 $x=m y$ 坐标中，从任一时刻到终时的对应是保序收缩。

具体地，可先在路径测度的支撑上考虑两端位置。上述提升不等式对所有有理时刻及整数偏移同时成立，再按连续性延拓到所有时刻和支撑中的路径对。局部连续选择提升足够，整数偏移已全部考虑。在任一时刻，给定起点 $x$ 只有一个终点参数 $x_b$。对应在支撑内是 $1$-Lipschitz 的，终点参数充满整个终时圆。在支撑的空隙作常值延拓，得到非降的一次映射
$$
       g_\tau:\mathbb R/(m(\tau)\mathbb Z)\longrightarrow
                    \mathbb R/(m(b)\mathbb Z),\qquad
                          0\le g_\tau'\le1 .                          \tag{7}
$$
空隙两端的提升取同值，因为终点圆没有空隙。非降提升度数为一的含义是 $g_\tau(x+m(\tau))=g_\tau(x)+m(b)$。此延拓也可由任意可数稠密的支撑路径集取上下极限，因而可测。终点的 Lebesgue 几乎每点只有一个原像，因为常值区间的像至多可数。于是 $\beta_\tau$ 在 $x$ 上的投影恰为 $g_\tau'\,dx$，它与该测度都推到终时的 Lebesgue 测度，且在常值区间上无质量。

记 $\ell_a=(1-g_a')\,dx$，其总量为 $\Delta=m(a)-m(b)$。写回 $y$ 坐标时，对每个光滑 $\varphi$，
$$
 \left|\int\varphi\,d\ell_a-
             \int_a^b\int\varphi\,d\nu_\tau\,d\tau\right|
 \le C\|\varphi'\|_\infty\Delta(b-a).                                  \tag{8}
$$
这是把存活路径的运输方程从 (5) 中减去后，投影到 $y$ 并对时间积分。两种质量之差在每一刻至多为 $\Delta$，$v$ 有界。在几乎每个 $a$，$\ell_a/(b-a)$ 当 $b\downarrow a$ 时弱收敛到 $\nu_a$。这里可先在可数稠密的测试集取 Lebesgue 点，再用总质量界。坐标 $x=m(a)y$ 的变换不影响结论。

对终时圆上任一标量 Lipschitz 测试函数 $p$ 和任一单位方向 $e$，有精确恒等式
$$
 \int p\,e\cdot dX_b
 =\int(p\circ g_a)\, e\cdot dX_a
   -\int_a^b\int (p\circ g_\tau)' e\cdot R_\tau\,dx\,d\tau .           \tag{9}
$$
左侧各积分中的 $dX$ 都是空间 BV 导数。先分部积分，右边第一项化为对终点坐标按 $-p'$ 积分的起始位置。再用 (6) 积分路径位置的变化，利用 (7) 换元。各时刻的路径边际由图测度控制，故不需要指定空间跳点的代表。特别地，若 $\tau$ 接近 $b$，$g_\tau$ 在归一化圆上与恒等映射一致接近，误差为 $O(b-\tau)$，由 $|v|\le C$ 和空隙上的延拓直接得到。

## 4　有限尺度下的时间不等式

本文用[方向测试稿](DirectionalTests.zh.md)的 (1)。记
$$
       G(v)=\frac{\sqrt v}{1+\kappa\sqrt v},\quad
       B(l)=\sup_{v\ge0}\{G(v)-lv\},\quad
       l_0=G'(1/S).
$$
固定 $\kappa>0$、$\Lambda>G'(1/C)$ 和任意 $\theta>0$。先固定小尺度 $h$，取 $\eta=h^4$。用 $e_\beta=(\cos\beta,\sin\beta)$。沿曲线记 $\mathcal F_h(\tau)=\mathcal F_h(X_\tau,m(\tau))$，这里 $X_\tau$ 在带时刻下标时表示该切片的曲线。这个函数连续，包括两端。

在起始切片 $a$ 取任一极小点 $l$。用[收缩引理](Compression.zh.md)从 $g_a$ 作终时测试上界 $l_b$。记
$$
        L_h(x)=\max_{\operatorname{dist}(x,z)\le(3\Lambda+2)h}l(z).
$$
在终时，给每个方向取任一个达到内层最大值的测试 $p_{\beta,b}$，上界用 $l_b$。由 (9) 和收缩引理，$\Delta\le h$ 时，
$$
 \begin{split}
 \mathcal F_h(b)-\mathcal F_h(a)
 &\le -\int B(L_h)\,d\ell_a+\theta\Delta \\
 &\quad -\frac14\int_0^{2\pi}\int_a^b\int
                   (p_{\beta,b}\circ g_\tau)'e_\beta\cdot R_\tau
                                               \,dx\,d\tau\,d\beta .
 \end{split}                                                          \tag{10}
$$
关键在于两个极值的方向。终时外层用一个可行上界，内层用真极大点。该极大点拉回起始端是可行的，故起始端的极大值不小于拉回配对。这样完全避免了对时空变化的极值参数求导。

固定 $h$ 后，$p$ 的 Lipschitz 界有限。由 (4)，$\int |R|dx$ 一致有界。故 (10) 给出 $\mathcal F_h(b)-\mathcal F_h(a)\le C_h(b-a)$，先对短区间成立，再由分割对所有区间成立。减去 $C_h\tau$ 后是非增函数，因此有几乎处处导数，且对每个 $a<b$，
$$
           \mathcal F_h(b)-\mathcal F_h(a)
                  \le\int_a^b \mathcal F_h'(\tau)d\tau .               \tag{11}
$$
若有奇异部分也只会使左侧更小。

在导数存在且 (8) 有弱极限的时刻 $a$ 令 $b\downarrow a$。再要求 $a$ 是 $R$ 在单位圆 $y$ 上取值于 $L^1_y$ 的 Lebesgue 点。这些要求只排除零测时间集。在起始端内层极大点中，选使 $-\int p'e_\beta\cdot R_a\,dx$ 最大者，记为 $p_\beta$。这是关于 $p$ 的连续目标，因为一致收敛和固定的 Lipschitz 界使导数弱星收敛，可测选择见方向测试稿第 1 节。写 $P=\tfrac14\int e_\beta p_\beta\,d\beta$。则
$$
         \mathcal F_h'(a)\le
             -\int B(L_h)\,d\nu_a+\theta d(a)-\int P'\cdot R_a\,dx .   \tag{12}
$$

为核对最后一项，固定方向，把各圆拉回单位圆。$l_b$ 一致趋于 $l$，由 $g_a$ 接近恒等与下包络定义即可。$p_{\beta,b}$ 的任一一致极限都是初始端的内层极大点，理由是可行集与配对的连续性。取给出时间差商该方向上极限的子列，再取一致收敛子列。对所有 $a\le\tau\le b$，$p_{\beta,b}\circ g_\tau$ 一致趋于同一极限，导数有共同上界。故与固定 $L^1_y$ 向量场的导数配对一致收敛，先用光滑函数再逼近即可。$dx$ 对 $y$ 的伸缩正好抵消导数中的因子。将 $R_\tau$ 换成 $R_a$ 的时间平均误差趋零。这样得到逐方向的上极限估计，对角度积分用固定 $h$ 的统一上界和反向 Fatou 引理即可。这也说明不需要不同时间之间可测地选取同一组极小点。

## 5　去掉尺度、惩罚和乘子上界

在 $\alpha>0$ 的几乎所有时间，由[方向测试稿的空间引理](DirectionalTests.zh.md)可得
$$
      L_h\to l_0\ \text{一致},\qquad
           \int P'\cdot R\,dx\to\int_{\{S>0\}}(l_0\xi)'\cdot R\,dx.
$$
特别地，由 (4) 及空间引理，
$$
       \left|\int P'\cdot R\right|
          \le C_\theta\alpha\sqrt D\sqrt{D+h^2}
          \le C'_\theta(d+\alpha).
$$
这就是全时间区间上与 $h$ 无关的可积上界。在 $\alpha=0$ 时，(12) 的右边至多为 $\theta d$，无需空间应力的信息。固定任一趋零的尺度列，把 (12) 代入 (11)，用反向 Fatou 引理。两端用方向测试稿第 6 节，得到
$$
 \begin{split}
 \left[\int G_\Lambda(|X_x|)\,dx\right]_a^b
 \ \le\ &\theta\int_a^b d\,d\tau \\
 &+\int_{[a,b]\cap\{\alpha>0\}}
       \left[-\int B(l_0)\,d\nu_\tau-
                    \int_{S>0}(l_0\xi)'\cdot R\,dx\right]d\tau .       \tag{13}
 \end{split}
$$
这里 $G_\Lambda(v)=\min_{0\le l\le\Lambda}(B(l)+lv)$。右边两个极限积分可测，例如由空间差分逼近和连续代表取得。取 $\theta\downarrow0$，再令 $\Lambda\uparrow\infty$，左边由有界收敛得到真正的 $G$。这两次取极限不需要令原来的曲线序列再取子列。

## 6　两项正好抵消到所需阶

在 $S>0$ 上取 $v=1/S$，此处 $v$ 仅表示标量变量。$B(l_0)=G(v)-vG'(v)\ge0$，故 (13) 可仅保留 (3) 给出的损失下界。另一项为
$$
     -(l_0\xi)'\cdot R
         =3\alpha\gamma S
                   \big[-v^2G''(v) S_x^2+vG'(v) S^2|\xi_x|^2\big].
$$
由
$$
     vG'-G-2v^2G''=-\kappa^2 G^3,\qquad
                        2vG'-G=-\kappa G^2
$$
得到
$$
 \boxed{\displaystyle
 \left[\int G(|X_x|)\,dx\right]_a^b
   +\int_{[a,b]\cap\{\alpha>0\}}\int_{S>0}\!
      \alpha\gamma S
     \left[\tfrac32\kappa^2 G(1/S)^3 S_x^2+
                3\kappa G(1/S)^2 S^2|\xi_x|^2\right]dx\,d\tau\le0 .}   \tag{14}
$$
这就是原稿式 (19) 在 $x=my$ 坐标中的形式。它在每对端点上成立。令 $\kappa\downarrow0$，由单调收敛与 $\int |X_x|dx$ 有界即得 (2)。每个固定的正截断在正物理时长的区间上严格下降。否则 (14) 强迫几乎每个推进物理时间的切片上 $W$ 为常值，由零集零测可知非零，于是 $X_x$ 是非零常向量且没有奇异部分，与周期性矛盾。没有因此宣称未截断的量严格下降。

沿切片损失有界的移动时间序列，原来实际曲线的相位恢复仍由原 L4 稿第 1 节得到。原项目已核验的是带额外耗散条件的版本。本文的图测度运输、方向测试和压缩估计是新的书面论证，未包含在原有 Lean 核验内。
