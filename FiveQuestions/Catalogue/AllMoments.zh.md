# 任意周期、任意应力下，怎样从拐点计数读出能量尺度

[一处椭圆的限制](LocalEllipse.zh.md) · [正应力比的能量窗口](EnergyWindow.zh.md) · [直径分布与实现](DiameterLaw.zh.md) · [原项目的振子估计](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/UniformRadius.md)

## 1　结论

沿用[局部定理](LocalEllipse.zh.md)的单位生成元、$S,r,R,H,j,A,c,\gamma$ 和振子周期 $P$。以下全部取完整的闭合遍历，可重复，$L$ 为弧长，$U=L\int k^2ds$，$\langle f\rangle=L^{-1}\int f\,ds$。记
$$
  D=\sqrt{1+R^2},\quad R^2=|S|+|X|^2/c,\quad r=\sqrt{|S|},\qquad
  B=\sqrt{\langle D^2\rangle},\quad
  h=\sqrt{\langle k^2\rangle/(2\gamma)} .
$$
定义 $2M$ 为曲率变号处数目。关于 $M$ 的渐近式也适用于仅数简单零点或数全部不同零点。非圆解的零点有限，因为曲率解析、周期且不恒为零。

**定理一。** 对所有非圆闭合相似解，一致有
$$
       B\asymp h,\qquad M\le C\sqrt U .
$$
当 $A$ 充分大时还有 $M\ge c_0 A^2$。当 $h\to\infty$ 时，无需最小应力或周期条件，
$$
   \langle r^2\rangle=h^2+o(h^2),\qquad
             PM/L=\langle r\rangle+o(h).                              \tag{1}
$$
所以在 $h\to\infty$ 时，
$$
          \boxed{\displaystyle
             \frac{4\sqrt\pi M}{\sqrt U}
                 =\frac{\langle r\rangle}{\sqrt{\langle r^2\rangle}}
                     +o(1) .}                                        \tag{2}
$$
特别地 $U/(16\pi M^2)$ 的下极限至少为一。趋于一的充要条件是 $r/h$ 在归一化弧长的均方意义下趋于一。

**定理二。** 设 $h\to\infty$，且最短支撑周期 $\mathcal L$ 或旋转率满足
$$
            \min\{\log(2+\mathcal L),\log(2+1/|b|)\}=o(h^2),           \tag{3}
$$
其中 $b=0$ 时第二项按无穷计。若 $\min |S|/A^2\to0$，则
$$
           \boxed{\displaystyle
          \liminf \frac{U}{16\pi M^2}\ge\frac{32}{3\pi^2}.}           \tag{4}
$$
右侧约为 $1.08076$。**不要求**最小应力的绝对值有下界。全圆即使有一段的应力远小于通常的快振子尺度，(4) 仍成立。若相对应力的最小值趋于 $t_0^2>0$，则在 (3) 下比值趋于
$$
 J\left(\left(\frac{1-t_0^2}{1+t_0^2}\right)^2\right),
 \qquad J(x)=\overline{(1+\sqrt x\cos\theta)^{1/2}}\,
                 \overline{(1+\sqrt x\cos\theta)^{3/2}},              \tag{5}
$$
横线在这里是关于 $\theta$ 的全周期平均。这就是[正应力比的系数](EnergyWindow.zh.md)。式 (4) 的右侧恰好等于 $J(1)$。

**所有可能的极限值。** 在 $h\to\infty$ 的非圆解中，$U/(16\pi M^2)$ 的全部可能极限恰为扩展区间 $[1,+\infty]$。在 (3) 且最小应力占比趋零的子类，全部可能极限恰为 $[32/(3\pi^2),+\infty]$。两种实现均可用无镜面的原始解。这里的条件 $h\to\infty$ 关注弧长平均的曲率平方，不能只由 $U\to\infty$ 推出。

## 2　两个局部事实

先说明尺度改变时的一致控制。由 $|S_s|\le |X|\le\sqrt c D$ 和 $|X_s|=1$，
$$
                           |D_s|\le C                                 \tag{6}
$$
几乎处处。设取一列标记点，在这些点上 $D_0=D(s_0)\to\infty$。取
$$
     \tau=(s-s_0)/D_0,\quad Y=X/D_0,\quad
             W=S/D_0^2,\quad \Pi=W/\sqrt{|W|},\qquad Z=Y/\sqrt c .
$$
零处令 $\Pi=0$。在任意有界 $\tau$ 段上，$Y,W$ 有一致的界和 Lipschitz 界，可以取局部一致极限。以下提到极限路径时使用相同字母。全局半径估计在 $A$ 大时给出 $D_0\le C A$、$|b|\le C A^{-2/3}$。若 $A$ 有界，位置也有界。事实上由[旋转率定理](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/UniversalPitch.md)，$a$ 有绝对正下界。在最大半径处 $|k_{ss}+k^3/2|=a|X|$。若半径趋于无穷，$k,k_s$ 有界而切向在一小段上变化很小，故该力在这段上保持同号且模至少为最大值的一半。这与 $k_s$ 有界矛盾。于是 $D_0\to\infty$ 必有 $A\to\infty$。

**正应力的部分。** 在 $|\Pi|>0$ 的开集上，置 $d\tau=|\Pi|\,d\sigma$。极限满足
$$
              Z_\sigma=\omega\Pi,\qquad
         \Pi_\sigma=-\omega Z,\qquad \omega=\sqrt c/3.                \tag{7}
$$
在其任一紧子区间上，$k^2/(2D_0^2)$ 关于 $\tau$ 的弱极限为 $\gamma |W|$。这是[平均方程](Envelope.zh.md)的局部形式。具体在 (4) 中用 $D_0$ 缩放后，每个光滑周期系数减去均值可取周期原函数，乘 $D_0^{-2}/\sqrt{|W|}$ 作分部积分，余项在上述紧集上趋零。$T=(u-iv)e$、$S_s=-(dX\cdot N)N$ 给出 (7)，$k^2/(2D_0^2)=|W|u$ 给出后一断言。此处 (4) 指[局部椭圆稿第 2 节](LocalEllipse.zh.md)的方程。

在每个正应力分支上 $|Z|^2+|\Pi|^2$ 恒定。两列向量线性无关时，分支是整条实轴。线性相关时，设模平方和为 $\lambda^2>0$，则分支恰为一次完整的直径穿越，$\tau$ 长度为 $2\lambda/\omega$，在直径上速度为 $\omega$。这是因为简谐运动能继续到 $\Pi$ 的两个相邻零点，它们之间 $\Pi/|\Pi|$ 恒定。不存在一个内部正应力的真子区间作为极大分支。

**应力消失而位置不为零的部分。** 若在某个开区间上极限 $W=0,\ |Y|>0$，则
$$
        Y_\tau=\sigma_0 Y/|Y|,\quad \sigma_0\in\{-1,1\}\text{ 固定},
$$
且对未取极限的曲线，在该区间的每个紧内部子区间有
$$
          |k|\le C |b|/D_0+C e^{-c_1D_0^{4/3}},\qquad
          |k_s|\le C |b|/D_0^2+C e^{-c_1D_0^{4/3}}.                  \tag{8}
$$
常数可依赖所选区间。因此在这里 $|S|=O(D_0^{-8/3})$。以下给出证明。
先证在这些子区间上 $r/D_0\le C D_0^{-2/3}$。否则沿一列点有 $p_0=r/D_0\to0$ 而 $p_0 D_0^{2/3}\to\infty$。在[全局半径稿](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/UniformRadius.md)式 (3)、(4) 的局部估计中用 $D_0$ 作尺度，取下限 $p_0/2$。该估计只要求初始模平方和有界且有正下界，在第一次碰到所选下限前，有界 $\sigma$ 段上的谐振子误差为
$$
                O(D_0^{-2}p_0^{-2}+|b|)=o(p_0).
$$
具体地，在该段上 $|Y|$ 远离零且 $|\Pi|$ 很小时，校正后的 $\Pi$ 在初始 $dY$ 上的投影导数有严格负上界，把误差 $C D_0^{-2}|\Pi|^{-3}$ 按这个单调投影积分即可。选取正向或反向，使谐振子解的 $|\Pi|$ 起初不减。它在固定短段内维持至少 $p_0$，并在该段末端达到与 $D_0$ 无关的正值，因为位置有正下界。可将这段取得使对应的 $\tau$ 位移小于距外区间的余量。首次离开估计排除真实解碰到 $p_0/2$，于是与 $W\to0$ 矛盾。

在内坐标 $x=D_0^{1/3}(s-s_0)$，令 $\epsilon=D_0^{-4/3}$，
$u=k/D_0^{1/3},\ v=k_s/D_0^{2/3}$。刚才的估计保证 $u,v$ 有界。每个紧内部段上 $u,v$ 一致趋零，且 $T$ 与 $dY$ 趋于平行或反平行。否则以违反条件的点为中心，在内坐标上得到一条有界的整轴冻结解，$Y$ 恒为非零向量 $Y_*$，$d\to1$，$\mathscr W=(u^2/2)T+vN$ 满足
$$
                     (\mathscr W\cdot Y_*)_x=-(Y_*\cdot N)^2.
$$
向任一端平移取局部极限，投影恒定迫使切向恒定，进而 $u=v=0$。投影的两端极限均为零，单调性迫使原冻结解也如此。故在一整段上可写 $T=\sigma_0 e^{i\theta}dY/|Y|$，$\theta$ 一致趋零，符号固定。这已给出极限的 $Y_\tau$。

还可提高精度。记 $m=|Y|$，则
$$
     \theta_x=u-\sigma_0\epsilon(a\sin\theta+b\cos\theta)/m,\quad
     u_x=v,\quad v_x=-u^3/2+\sigma_0 m\sin\theta,\quad |m_x|\le\epsilon .
$$
令 $z=(\theta,u-\sigma_0\epsilon b/m,v)$。有
$$
          z_x=(z_2,z_3,\sigma_0 m z_1)+o(1)|z|+O(\epsilon^2 |b|),      \tag{9}
$$
其中余项是向量的模估计。这里 $m$ 有固定正的上下界。在完全位于所考察段内的固定宽窗口上，存在统一 $J,C$ 使得
$$
     |z(x)|\le \tfrac12\sup_{|y-x|\le J}|z(y)|+C\epsilon^2|b|.
$$
否则依次用 $J=C\to\infty$ 选反例，用窗口上界归一化，在中心附近取极限。得到 $z_1'''=\sigma_0 m_* z_1$ 的有界整轴解，$m_*>0$，三个分量在中心的向量模至少 $1/2$。然而三个特征根实部均非零，故只有零解。对再缩小的内部段可向外迭代至少常数倍 $\epsilon^{-1}$ 次。于是 $|z|\le C\epsilon^2 |b|+C e^{-c_2/\epsilon}$。恢复量纲并缩小指数常数就得到 (8)。

## 3　位置的二次矩不会远大于弯曲能

先证 $B\le C(1+h)$。否则有一列曲线 $B\to\infty$ 而 $h/B\to0$。在每条曲线上按 $D^2ds/(L B^2)$ 取起点 $s_0$，并设 $ds/dv=D(s)$，$s(0)=s_0$。将 $D(s(v))/D_0$ 记为 $g(v)$。由 (6)，$e^{-C|v|}\le g(v)\le e^{C|v|}$。在 $v$ 的周期圆上，初始权是 $D^3dv/(LB^2)$，所以对任意可积函数 $f$，
$$
    \mathbb E\left[g(v)^3 f(s(v))\right]=\mathbb E f(s_0).
$$
取 $f=1$ 及 $f=k^2/D^2$，有
$$
 \mathbb E[g(1)^3+g(-1)^3]=2,\qquad
 \mathbb E\int_{-2}^2\frac{k(s(v))^2}{D_0^2}\,dv\longrightarrow0 .   \tag{10}
$$
又 $\Pr(D_0\le B^{1/2})\le B^{-1}$。取固定 $d>0$，使 $2+d<2\cosh(3/\sqrt c)$。第一式保证 $g(1)^3+g(-1)^3\le2+d$ 的事件有固定正概率。故可逐条选点使这条上界成立，$D_0\to\infty$ 且第二式中的积分趋零。

由于 $d\tau/dv=g(v)$ 有一致的正下界和上界，取子列后可在两种时间间换元。由第 2 节的正应力平均，极限路径在 $-2<v<2$ 上必有 $W=0$。于是 $|Y|=\sqrt c\,g>0$，由径向速度定律得 $g'(v)=\sigma_0 g(v)/\sqrt c$，$g(0)=1$。这给出 $g(1)^3+g(-1)^3=2\cosh(3/\sqrt c)$，矛盾。证明了所要的上界。

因 $k^2\le2|S|$ 有 $h\le C B$。最后，$\int kF=aL$ 和 $\int F^2=a\int k^2/2$ 给出 $\langle k^2\rangle\ge\sqrt{2a}$。两式分别由 $(dX\cdot T)'=a-kF$ 及 $S_s\cdot dX=-F^2$ 积分得到。$a$ 有绝对正下界，故 $B\asymp h$。

## 4　应力过零时仍可数拐点

取快空间坐标 $dz=D(s)\,ds$。对于 $z$ 长度为 $J\ge1$ 的窗口，记 $n_J$ 为其半开区间内的曲率零点数，周期重复时按次数计。可选数变号点、简单零点或全部不同零点。固定 $J$，在 $D_0\to\infty$ 时具有下列一致的窗口估计。这里 $D_0$ 是窗口起点的 $D$，$C$ 与 $J$ 无关，
$$
 \begin{split}
  \limsup \left|n_J-\frac2P\int_0^J \frac rD\,dz\right|&\le C,\\
  \limsup \frac1{D_0}
            \left|\int_0^J \frac{k^2/2-\gamma r^2}{D}\,dz\right|&\le C .
 \end{split}                                                         \tag{11}
$$
先在 $z$ 窗口上用 $\ell=D_0(s-s_0)$ 作变量。由 (6)，$D/D_0\to1$ 一致，窗口长度变成 $J+o(1)$。取 $K=k/D_0$，沿 $\ell$ 的方程为
$$
    K''=-K^3/2+F/D_0^3,\qquad
    K'''=-\tfrac32 K^2 K'+(dX\cdot T)K/D_0^3-b/D_0^4 .                \tag{12}
$$
其中 $X$ 为原位置，第二式的 $dX$ 指复乘而非微分。任意极限是某个 $\rho U_0(\rho\ell+\phi)$，$\rho=\lim r(s_0)/D_0\in[0,1]$，收敛至少为 $C^1$。当 $\rho>0$ 时，极限的零点简单，计数与 $2\rho J/P$ 相差至多常数。积分第二行由完整周期抵消，最后一段费用至多 $C\rho$。

当 $\rho=0$ 时，第二行显然成立。第一行不能从一致收敛直接读出。如果有四个不同的零点，则 $K,K',K'',K'''$ 分别在窗口里有零点。设窗口长度为 $l$，则
$\|K'\|_\infty\le l^2\|K'''\|_\infty,\ \|K\|_\infty\le l^3\|K'''\|_\infty$。
在 (12) 中减去 $K'''$ 为零处的等式，常数 $-b/D_0^4$ 消失，得到
$$
 \|K'''\|_\infty\le
  \left(3\|K\|_\infty^2l^2+
                   2\sup |X|\,l^3/D_0^3\right)\|K'''\|_\infty .
$$
括号趋零，所以 $K$ 必恒为零，与闭合和解析性矛盾。因而至多三个零点。同样的论证在任意起点、充分小的固定 $z$ 长度上都适用，因为 $D_0\ge1$，(6) 保证 $D/D_0$ 和 $|X|/D_0$ 有界。这给出任意窗口的粗界 $C(1+J)$。

将 (11) 在 $z$ 圆上对所有起点积分。每个点在长度 $J$ 的起点集合中被计算，允许按重复次数计。对于 $D_0$ 大于依赖于 $J$ 的阈值的起点，使用 (11) 加一个单位余量。其余起点上的所有窗口量有只依赖于 $J$ 的界，起点集合的 $z$ 长度至多 $C_J L$。于是
$$
 \begin{aligned}
 \left|2M-(2/P)\int r\,ds\right|&\le C LB/J+C_J L,\\
 \left|\int(k^2/2-\gamma r^2)\,ds\right|&\le C LB^2/J+C_J L .
 \end{aligned}                                                       \tag{13}
$$
这用了 $\int dz\le L B$ 和 $\int D\,dz=L B^2$。先让 $h\to\infty$，再令 $J\to\infty$，得到 (1)。粗计数界直接给出 $M\le C LB\le C'\sqrt U$。由 $P^2\gamma=8\pi$（见[能量窗口](EnergyWindow.zh.md)），(1) 就是 (2)。其余等号判据由 $\langle(r/h-1)^2\rangle$ 展开即得。

还需下界 $M\ge c_0 A^2$。在 $r=A$ 处以 $A$ 作局部尺度，有一段长度 $\ge c_1 A$ 的弧上 $r\ge A/2$，因为 $|S_s|\le C A$。可以把 $c_1$ 取到该段不超过一整圈。事实上由 (7) 的局部比较，$r=A$ 处正向走固定的充分小 $\tau$，位置 $X/A$ 有统一正的位移下界，故整圈长度至少为常数倍 $A$。在这段上由 (4) 的快相位式（[局部椭圆稿](LocalEllipse.zh.md)），沿弧长的相位导数为 $r+O(A^{-1})$，每快周期有两个简单零点。这就证明了下界。

## 5　两次矩之间的严格改进

在 (3) 且最小应力占比趋零时，用 $h$ 作空间尺度，以归一化弧长随机选一个起点。取 $u=(s-s_0)/h$，记录
$$
           Z=X/(\sqrt c\,h),\qquad W=S/h^2,\qquad \Pi=W/\sqrt{|W|}.
$$
零处仍作连续延拓。由第 3 节，起点的 $|Z|^2+|W|$ 期望有界。由 $|Z_u|\le1/\sqrt c,\ |W_u|\le\sqrt c|Z|$，在起点落于任一固定紧集时，整条路径在局部一致拓扑下相对紧。故其概率分布有弱收敛子列，极限对 $u$ 平移不变。为说明极限中逐条路径的结论，只需考察实际路径的局部一致收敛列。每个极限概率支撑点都是这样一列的极限，因为它的每个开邻域最终有正概率。

在 $|\Pi|>0$ 的开集上，(7) 仍成立。此处局部尺度与 $h$ 可比。[局部椭圆稿式 (12)](LocalEllipse.zh.md)给出 $\det(Z,\Pi)=0$。故每个正分支都是一次完整的直径穿越。固定时刻零属于正分支时，令 $\lambda=\sqrt{|Z(0)|^2+|\Pi(0)|^2}$，它是这条直径的半径。若 $|\Pi(0)|=0$，另定义 $\lambda=0$，无论当时位置如何。

**取样引理。** 当 $\lambda>0$，给定所走的完整直径和方向，当前点在其上均匀分布。一个无需作条件分解的证明如下。取任意有界连续测试，先将半径限制在 $[d_0,d_1]\subset(0,\infty)$。对每个正分支，从测试值中减去该分支上的均值，只在半径范围内计算。沿 $[-T,T]$ 积分后所有完整分支抵消，至多有两个端点分支留下，其总长度至多 $4d_1/\omega$。取期望除以 $2T$，用平移不变性并让 $T\to\infty$，即得结论。再穷尽所有正半径。这个论证也适用于带方向和半径的有界可测测试。

在该分支上，以有向坐标 $\lambda x$ 表示位置，则 $x$ 在 $[-1,1]$ 上均匀，而 $|\Pi|=\lambda\sqrt{1-x^2}$。因此
$$
 \mathbb E|\Pi(0)|=\frac\pi4\mathbb E\lambda,\qquad
        \mathbb E|\Pi(0)|^2=\frac23\mathbb E\lambda^2\le1.             \tag{14}
$$
最后的不等式是用有界截断后再取极限，由 (1) 即得。原序列 $r/h$ 的二次矩有界，故一次矩一致可积，在所取子列上 $\langle r\rangle/h\to\mathbb E|\Pi(0)|$。由柯西不等式，
$$
            \left(\mathbb E|\Pi(0)|\right)^2
                  \le\frac{3\pi^2}{32}.
$$
代入 (2)，证明 (4)。如果在 (4) 中达到等号，则在每个这样的概率极限中，$\lambda=\sqrt{3/2}$ 几乎处处，二次矩没有损失。允许不同直径具有不同方向。在这个证明中，接近零应力的长弧若保留正概率，只会使 (14) 对一次矩给出的上界更小。

## 6　取值范围和相邻问题

若最小应力占比趋于 $t_0^2>0$，由 $h\le C A$，(3) 也以 $A$ 为尺度成立。此时[局部定理](LocalEllipse.zh.md)保证轴比在全圆上一致趋于 $t_0$，故[能量窗口稿第 2 节](EnergyWindow.zh.md)的平均直接给出 (5)。当 $t_0$ 从一趋于零，连续函数 (5) 在两端分别取 $1$、$32/(3\pi^2)$。要实现中间各值，可用[原有的无镜面椭圆构造](EnergyWindow.zh.md)，它使轴比本身趋于所需常数，$h$ 与 $A$ 同阶。此处为实现定理一的无条件区间，不对这批构造另加 (3)。

[直径分布稿](DiameterLaw.zh.md)证明了 $[32/(3\pi^2),+\infty]$ 内每个值都由满足 (3) 的无镜面原始闭合解实现。这样得到第 1 节的两个精确区间。固定一个转数不能任意使用第一种构造。第二种构造的转数为零。式 (1) 处理的是弯曲能密集的极限，未对峰值有界、仅靠越来越长的支撑轨道产生的高能图形给出完整枚举。
