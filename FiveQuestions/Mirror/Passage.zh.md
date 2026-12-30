# 从固定轴比到小轴比的一致返回估计

[总定理](Unbounded.zh.md) · [横截交点](Crossing.zh.md) · [周期闭合](Closing.zh.md)

本篇讨论相似生成元 $a=1,b=0$。最后在一个固定的正轴比区间中用到对 $b$ 的一阶导数，届时只需[已有的正则平均公式](README.zh.md)。这里 $t$ 为轴比，与流的物理时间无关。

## 1　截面、时钟和需要的估计

沿用[原方程与修正坐标](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/MirrorDefect.md)第 1 节。$U''=-U^3/2,\ U(0)=\sqrt2,\ U'(0)=0$，周期 $P$，$u=U^2/2,\ v=U'$，$\kappa=2\pi/P,\ \gamma=\overline u,\ c=3\gamma,\ \omega=\sqrt{\gamma/3}$。$m$ 为偶数，
$$
 \varepsilon=(mP)^{-1},\quad \Delta=P\varepsilon,\quad h=\varepsilon\phi .
$$
用 $R=\varepsilon^{-1/2}$，$Y=X_{\rm plane}/R,\ \Pi=\sqrt w\,S/|S|,\ w=|S|/R^2$。在时间 $\sigma$ 下，$ds_{\rm arc}=R\sqrt w\,d\sigma$，方程为
$$
 \dot Y=\Pi(u-iv),\qquad \dot\Pi=\Pi(-v/2-iu)L,\qquad
 \dot\phi=w/\varepsilon+UL/2,\qquad
 L=v\operatorname{Re}(Y/\Pi)+u\operatorname{Im}(Y/\Pi).
 \tag{1}
$$
在复延拓中，$P_+=\Pi,P_-=\overline\Pi,Y_+=Y,Y_-=\overline Y$ 是四个独立复变量，$w=P_+P_-$。相位 $\phi$ 沿实轴前进。平均场 $\dot Y=\gamma\Pi,\ \dot\Pi=-Y/3$ 的坐标是
$$
 \Pi=e^{i\vartheta}B(\cos\xi+i t\sin\xi),\qquad
 Y=\sqrt c\,e^{i\vartheta}B(\sin\xi-i t\cos\xi),\qquad
 E=B^2(1+t^2),\qquad J=\det(Y,\Pi)=\sqrt c\,B^2 t .
$$
下文 $p(E)=\pi E/(2\omega),\ e_* = 2\omega/\pi$。定义
$$
 \nu=(1-t^2)/(1+t^2),\quad
 H=\frac E{2\omega}(\xi+\nu\sin(2\xi)/2),\quad
 T=H-p(E)/2,\quad
 r(E,J)=\frac E{2\omega}\left(\operatorname{atanh}t-\frac{t}{1+t^2}\right).
 \tag{2}
$$
$T$ 是平均半周内从应力最低点起算的时间，$\dot T=w$ 对平均场成立。$T=ir(E,J)$ 对应上临界点 $P_+=0$。$t$ 由 $J/E=\sqrt c\,t/(1+t^2)$ 求出。$r$ 在 $t\downarrow0$ 时与 $t^3$ 同阶。

设 $\mathcal D$ 为 (1) 的导数去掉 $(w/\varepsilon)\partial_\phi$。对 $Q=E,J,H,T$，$d_Q=0,0,1,1$ 依次取值。用零均值相位原函数定义
$$
 w\partial_\phi Q_1=d_Qw-\mathcal D Q,\qquad
 w\partial_\phi Q_2=d_Q UL/2-\mathcal D Q_1,\qquad
 Q_c=Q+\varepsilon Q_1+\varepsilon^2Q_2 .                   \tag{3}
$$
第一式均值为零来自平均场，第二式来自 $\phi\mapsto P/2-\phi$ 的奇性。于是
$\dot Q_c-d_Q\dot h=\varepsilon^2\mathcal D Q_2$。特别地 $T_c=H_c-p(E_c)/2$。在 $\phi=0\bmod P$、$\xi$ 接近零时，用局部平移图表 $s,e,j$，与 $H_c,E_c,J_c$ 的误差及导数误差为 $O(\varepsilon^2)$。图表中一个快周期恰使 $s$ 加 $\Delta$，$e,j$ 保持不变。反演为 $(s,e,j)\mapsto(-s,e,j)$。

图表可以同时取在 $0\le t\le t_+<1$ 上的一个连通邻域。只须在 $\xi=0$ 旁做图表。在该处 $w$ 有正下界，允许 $J=0$ 及其两侧。由 (3)，单步与平移的误差为 $O(\varepsilon^3)$。[平移图表的构造](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/SinglePass.md)第 1 节将这一误差除以 $\Delta$，再对共轭到平移的坐标映射取反演平均。所得误差为上述量级。需要在较高的固定竖线段上作图表时，逆像可沿虚 $\xi$ 轴延拓，那里 $\partial_\xi H=w/\omega$ 有正下界。可以一开始取同一截断高度，再在较小的共同宽度内工作。只在两端使用这个图表。

走 $m$ 个快周期，在终点把 $\xi$ 减 $\pi$，商去平面转动，回到同一图表。记输出为 $s',e',j'$。由于 $F^m$ 与单个快周期映射 $F$ 交换，增量在 $s$ 中有周期 $\Delta$。这给出圆柱
$$
 x=\kappa s/\varepsilon\bmod 2\pi,\qquad e,\qquad j
$$
上的映射 $D$，反演 $R_0(x,e,j)=(-x,e,j)$ 满足 $R_0 D R_0=D^{-1}$。沿轨道允许在图表内改用相邻若干个快截面。两次相邻的慢半周标记之间的实际步数因而可以略异于 $m$。

记
$$
 y=\kappa(1-p(e))/\varepsilon,\qquad
 X=x+y/2,\quad B=(B_e,B_j)=(e'-e,j'-j),\qquad
 C=\kappa\,[s'-s-1+(p(e)+p(e'))/2]/\varepsilon .
$$
从这里起 $X$ 是一个相位，$B$ 表示作用量的增量。精确地有
$$
 x'=x+(y+y')/2+C,\qquad X'=X+y'+C,\qquad
 B(-X-C,e',j')=-B(X,e,j).                                           \tag{4}
$$
最后一式把输出反演后作为输入。以下 $X$ 在傅里叶计算中取实提升。

### 一致估计

固定 $0<t_+<1$。取参考轴比 $0<t_0\le t_+$ 和
$$
 j_0=\frac{\sqrt c\, e_* t_0}{1+t_0^2},\qquad
 \eta=\varepsilon/t_0^3,\qquad M_e=t_0^2\sqrt\eta=\sqrt{\varepsilon t_0},\quad
 M_j=t_0,\qquad \mu(e,j)=\exp[-\kappa r(e,j)/\varepsilon].
$$
下述极限均为 $m\to\infty,\ \eta\to0$，包括 $t_0\to0$。常数可依赖于 $t_+$。用下标 $l$ 表示 $e^{ilX}$ 的系数，横线表示零频。在实参数 $(e_*,j_0)$ 附近，以固定小半径限制 $e$ 和 $j/t_0$。有
$$
\begin{aligned}
 &\bar C=O(\eta),\qquad
 \bar B_e=O(t_0^2\eta^2),\qquad \bar B_j=O(t_0\eta^2),             \tag{5}\\
 &|(B_i)_l|\le C_1 M_i(C_2|\mu|)^{|l|},\qquad
 |C_l|\le C_1\eta^{-1}(C_2|\mu|)^{|l|}\quad(l\ne0),                 \tag{6}\\
 &|(B_i)_{-1}|\asymp M_i\mu,\qquad i=e,j \quad\text{在实参数上}.    \tag{7}
\end{aligned}
$$
(5)、(6) 在上述尺度的复邻域也成立，所以 (6) 中除掉 $\mu^{|l|}$ 后可在原尺度求导。另有在实参数及固定小倍数的 $\eta$ 倍邻域上
$$
 \bar B_i=o(M_i|\mu|),\qquad (B_i)_{-1}+(B_i)_1=o(M_i|\mu|).
 \tag{8}
$$
因此实轴上两个作用量的首项都是非零正弦，符号在连通区间内不变。证明分四步。

## 2　正则区的估计

取 $X$ 为实轴中长 $2\pi$ 的一段，于是
$$
 s=p(e)/2-1/2+\varepsilon X/\kappa,\qquad
 T_c(0)=-1/2+\varepsilon X/\kappa+O(\varepsilon^2).                   \tag{9}
$$
开始时 $\xi$ 仍接近零。即使允许 $e$ 有固定大小的复变化，平均轨道最靠近 $P_\pm=0$ 的时间仍在 $h=1/2$ 附近。这个平移避免了对 $e$ 求导时因临界点水平移动而损失因子 $t_0^{-3}$。

先沿距离两个临界值都至少为小常数乘 $t_0^3$ 的参考路径工作。路径指 $T=h-1/2+\varepsilon X/\kappa$。本节还用到它在上下方向的平移，直至下面局部截面的小邻域。令
$$
 D_0=t_0+|h-1/2|^{1/3}.
$$
在这段正则区中 $|P_\pm|\asymp D_0$，$|Y_\pm|\le C_0$。这是 (2) 的逆坐标的一条一致估计。$t_0$ 远离零时用[固定轴比的反演条带](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/ComplexStrip.md)，闭条带边界除临界点处均正则。$t_0\to0$ 时，置 $q=\xi-\pi/2$。在 $q=0$ 附近
$$
 T=\frac E{2\omega}\left(\frac{2t^2}{1+t^2}q+
               \frac23\nu q^3+O(q^5)\right).
$$
$|h-1/2|/t_0^3\to\infty$ 的小 $q$ 区域取实立方根的连续支，$|q|\asymp |h-1/2|^{1/3}$。在有界比值区域除以 $t_0^3$，以 $q/t_0$ 为自变量，取实参数的收敛子列，极限为正倍数的 $z+\lambda z^3,\ \lambda>0$。从实轴出发，它在两临界高度之间有唯一延拓支。确实，三次多项式在有界值上不能有根逃向无穷，从实逆函数在单连通开带上延拓即可。在边界上，除两个临界值，仅有简单逆像。两个临界点对应 $P_\pm/t_0$ 各自的一个简单零点。紧性和隐函数定理给出估计，同时允许 $e,j/t_0$ 的固定小复变化。离开小 $q$ 区域则直接用正则逆函数。这里及以下都可先固定各截面，再缩小参数复邻域。

在这些区域 (1) 给 $\dot P_\pm=O(1),\ \dot Y_\pm=O(D_0),\ UL=O(1/D_0)$。状态可在 $P_\pm,Y_\pm$ 方向取半径为小常数乘 $D_0$ 的复邻域。$E,J,q,\vartheta$ 是正则坐标，因为 $t$ 离 $1$ 有正距离，且 $\vartheta$ 可由 $c\Pi^2+Y^2$ 的辐角恢复。由此 $\mathcal D$ 至多使 $D_0$ 的幂次降低一。用 $\mathcal D E=O(D_0),\ \mathcal D J=O(1),\ \mathcal D T=O(D_0^2)$ 代入 (3)，得到下表。表内的数为 $D_0$ 的幂次。
$$
\begin{array}{c|rrr}
 Q & Q_1 &Q_2 & (d Q_c/dh-d_Q)/\varepsilon^2\\ \hline
 E&-1&-4&-7\\
 J&-2&-5&-8\\
 T&0&-3&-6
\end{array}
$$
最后一列还用了 $\dot h=w+\varepsilon UL/2$，第二项与第一项之比为 $O(\eta)$。对轴角 $\vartheta$ 的局部提升同样可以作零均值修正，幂次与 $E$ 相同，因为其平均导数为零而 $\mathcal D\vartheta=O(D_0)$。

由 $\int_0^1 D_0^{-k}dh=O(t_0^{3-k})$（$k>3$），三行修正量从起点到任一正则入射截面的累计误差分别为
$$
 O(t_0^2\eta^2),\qquad O(t_0\eta^2),\qquad O(\varepsilon\eta).         \tag{10}
$$
不用修正量时，加上相应的 $O(t_0^2\eta),O(t_0\eta),O(\varepsilon)$。这些估计对真实解成立。在首次离开上述正则邻域以前作积分，用 (10) 得到的不变量、时钟和轴角误差在各自尺度上为 $o(1)$。这里时钟和两个不变量的局部尺度分别可取 $D_0^3,D_0^2,D_0$，由 $T_q=w/\omega$ 及前述展开可知，解回的状态偏差为 $o(D_0)$。故离开邻域不可能。出射时可用相同论证，从略有扰动的出射截面继续。若全程正则，终点 $T_c=s'+p(e')/2+O(\varepsilon^2)$，这就证明了 (5)。$X$ 在任何固定小复条带中变化也只引入 $O(\varepsilon)$ 的平移。

## 3　接近上临界值时的统一尺度

要证明 (6)，对负频移到
$$
 X=\kappa(ir(e,j)/\varepsilon+\chi-iL_*),\qquad 0\le\chi\le P,         \tag{11}
$$
其中 $L_*$ 是足够大的固定数。下临界值用共轭。可先在实参数上作移线，再用解析延拓保持系数恒等式。因而只需在实参数下检查中间高度，在复邻域内检查原线、终线及相邻的周期端点。

以下把上临界值附近的 $h$ 单位换成 $t_0^3$。令
$$
 p_+=P_+/t_0,\quad p_-=P_-/t_0,\quad \sigma_1=\sigma/t_0,\quad
 h_1=(h-1/2)/t_0^3,\quad W=p_+p_-,\quad L_1=t_0L .
$$
用 $\sigma_1$ 求导，(1) 化为
$$
 \frac{dY_+}{d\sigma_1}=t_0^2p_+(u-iv),\qquad
 \frac{dp_+}{d\sigma_1}=p_+(-v/2-iu)L_1,\qquad
 \frac{d\phi}{d\sigma_1}=W/\eta+UL_1/2 ,
 \tag{12}
$$
负号下标用共轭公式。$\eta$ 就是新小参数。平均场在 $p_+=0$ 处横截，$dp_+/d\sigma_1=-Y_+/3$。截面上的 $p_-,Y_+$ 上下有界且离零有正距离。由 (2) 可直接核对，上临界点为 $\xi=\pi/2+i\operatorname{atanh} t$，故 $P_-=-2i e^{-i\vartheta}Bt/\sqrt{1-t^2}$，$Y_+=\sqrt c\,e^{i\vartheta}B\sqrt{1-t^2}$，此处 $B$ 沿用 (2) 之前的振幅记号。当 $t_0\to0$ 这些缩放截面仍正则。

取 $\mathcal I$ 为平均场走到 $p_+=0$ 时的 $p_-,Y_+,Y_-$，把
$$
 \mathcal T=(T-ir(E,J))/t_0^3
     =-3p_- p_+^2/(2Y_+)+O(p_+^3)
$$
作为从该截面出发的时间。它正是平均场的 $W\,d\sigma_1$ 的原函数。展开式由 $dp_+/d\sigma_1=-Y_+/3$ 得到。余项系数可一致有界，直接用 (12) 的平均场构造这个积分即可。以 $\mathfrak D$ 表示 (12) 去掉 $(W/\eta)\partial_\phi$ 的导数。

在固定小截面邻域内，对 $\mathcal T$ 作两阶修正，对 $\mathcal I$ 作一阶修正，公式为 (3) 中 $w,L,\varepsilon,\mathcal D$ 换成 $W,L_1,\eta,\mathfrak D$。用上标 $\sharp$ 表示。设 $G=U(v-iu)/2$。在 $|\mathcal T|\ge K\eta$ 且 $K$ 足够大时有
$$
\begin{aligned}
 \mathcal T_1&=-G/4+O(p_+),\qquad \mathcal T_2,\mathcal I_1=O(|p_+|^{-2}),\\
 |d\mathcal T^\sharp/dh_1-1|&\le C_0\eta^2/|\mathcal T|^2,\qquad
 |d\mathcal I^\sharp/dh_1|\le C_0\eta/|\mathcal T|^2 .                  \tag{13}
\end{aligned}
$$
这是[单次通过第 3 节](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/SinglePass.md)的局部估计。为核对尺度改变，写 $C_0'=-Y_+/2,\ g_1=v-iu$。$\mathfrak D p_+$ 的首项为 $C_0'(v/2+iu)g_1$，$\mathfrak D p_-$ 的极部为 $C_0' p_-(v/2-iu)g_1/p_+$。$Y_\pm$ 的导数带因子 $t_0^2$ 且无极点。因此 $\mathfrak D\mathcal T/W=1+G'/4+O(p_+)$ 完全相同。之后每次 $\mathfrak D$ 至多增加一阶极点，再除以 $W$ 至多多一阶。$\mathcal T_1$ 的常数首项与状态无关，而相位方向的导数有一阶极点。直接代回给出 (13)，包括 $t_0\to0$ 的一致性。

能量要单独估计。用 $\mathcal E=E/t_0^2$，只用它的导数和差值。其表达式为 $p_+p_-+Y_+Y_-/(ct_0^2)$。由 (12) 得 $\mathfrak D\mathcal E=O(1)$，所有状态导数的正则部分也一致有界。故
$$
 \mathcal E_1=O(1/|p_+|),\qquad
                 |d\mathcal E^\sharp/dh_1|\le C_0\eta/|\mathcal T|^{3/2}.
 \tag{14}
$$
此处 $\mathcal E^\sharp$ 只用一阶修正。

### 两个坐标区的衔接

在 $h_1=\pm a_0$ 切开，$a_0$ 是小的固定正数。选择截面使两处既落在本节局部域中，又属于第 2 节正则区。在交叠处
$$
 \mathcal T^\sharp=(T_c-ir(E_c,J_c))/t_0^3+O(\eta^2).
 \tag{15}
$$
两边零阶相同。一阶修正完全相同，因为 $\mathcal T$ 是平均时间与两个平均不变量的函数，链式法则给出相同的零均值原函数。二阶余量一致有界的原因是 $r(E,J)/t_0^3$ 对 $E,J/t_0$ 有一致解析界。此处 $E_c-E=O(t_0^2\eta)$，$J_c-J=O(t_0\eta)$。于是 (9)、(10)、(15) 给出入射值
$$
 \mathcal T^\sharp=-a_0+\eta(\chi-iL_*)+O(\eta^2),\qquad
 \mathcal I^\sharp=\mathcal I_{\rm ref}+O(\eta).                        \tag{16}
$$
$\mathcal I_{\rm ref}$ 是与 $e,j$ 及初始轴角对应的平均截面值。起始图表的 $O(\varepsilon^2)$ 在除以 $t_0^3$ 后为 $O(\eta^2)$。这就是对时钟也作两阶修正的用处。

在 (11) 及其下方接近上临界值的水平线上，令 $\delta$ 是参考线到上临界值的竖直距离除以 $t_0^3$，在终线上为 $L_*\eta$。参考局部时间 $Z=h_1+\eta\chi-i\delta$，$|Z|\asymp |h_1|+\delta$。由 (13)、(14) 从入射端积分得
$$
\begin{aligned}
 |\mathcal T^\sharp-Z|&\le C_0\eta^2/\delta,\qquad
 |\mathcal I^\sharp-\mathcal I_{\rm ref}|\le C_0\eta/\delta,\\
 |\mathcal E^\sharp-\mathcal E^\sharp_{\rm in}|&\le C_0\eta/\sqrt\delta .
\end{aligned}                                                         \tag{17}
$$
中间线在 (16) 用 $-i\delta$ 代替 $-iL_*\eta$。入射半段可将分母中的 $\delta$ 改为 $|h_1|+\delta$，在出射半段从指定位置到右端的变化也有同样的尾界。证明先在 $|\mathcal T|\ge |Z|/2$ 且 $\mathcal I$ 仍在局部域的区间上积分。由于 $|\mathcal T-\mathcal T^\sharp|\le C_0\eta$，$|\mathcal I-\mathcal I^\sharp|\le C_0\eta/|\mathcal T|$，取足够大的 $L_*$ 即改进两条件。$\mathcal T=p_+^2$ 乘以一个解析单位，开方沿下半平面连续，故能通过整个小区间。复参数的终线也逐字适用，$r(e,j)$ 的复位移在 $Z$ 中已抵消。

出射处的 $J/t_0$ 由 $\mathcal I$ 的正则函数给出，其变化为 $O(1/L_*)+O(\eta)$。$E/t_0^2$ 的变化为 $O(\sqrt\eta)$。轴角的变化为 $O(t_0^2/L_*)+O(t_0^2\eta)$ 加上 $O(t_0^2\sqrt\eta)$ 的允许误差。为证明最后这个界，先在 $p_+=0$ 通过 $\mathcal I$ 计算轴角，利用 $dY_\pm/d\sigma_1$ 的因子 $t_0^2$。具体地说，截面 $Y_\pm$ 的函数等于当前 $Y_\pm$ 加 $t_0^2$ 乘一致正则函数，故对截面 $Y_\pm$ 的改变量在 (13)、(17) 中都可保留这个因子。由 $P_\pm=O(t_0)$ 和轴角公式即得所需界。

比较 (15) 两端，真实 $T$ 与参考 $T$ 的出射误差为 $O(t_0^3/L_*)+O(\varepsilon)$。这三项估计足以从右截面一直延拓到终点，因为第 2 节各局部尺度此后只增不减。终点图表可用，且
$$
 |B_e|\le C_0t_0^2\sqrt\eta,\qquad |B_j|\le C_0t_0,\qquad
 |C|\le C_0/\eta .                                                     \tag{18}
$$
第三项由 $T_c(1)-T_c(0)-1=O(t_0^3)$ 得出。固定 $t_+$ 后先选图表及截面，再增大 $L_*$，出射轨道始终留在所选延拓支内。估计也允许 $\chi$ 多走两三个固定周期，保证移线两侧准确相接。负频 $-l$ 的积分带因子 $\mu^l\exp(l\kappa L_*)$，因此 (18) 证明了 (6)。

## 4　首项不能消失

沿 (11) 置
$$
 V=h_1/\eta,\qquad p_+=\sqrt\eta\,p,\qquad p_-=r_1 .
$$
因 $m$ 为偶数，快相位为 $V$ 加整数个周期。(17) 给 $|p|^2\asymp L_*+|V|$，后式在任一固定有限 $V$ 区间内成立，常数不依赖于所取区间。在 $V$ 的紧集上 (12) 除以相位速度，$Y_\pm$ 导数趋零。$p,r_1$ 的极限方程只有 $Y_+$ 的入射值参与。取任意收敛子列，记截面参考值的极限为 $Y_*,Y_*^-,r_*$，设
$$
 C_*=-Y_*/2,\quad z=\frac{3p^2r_1}{4C_*},\qquad q=V+G(V)/4 .
$$
$C_*,r_*$ 皆非零。用 (13)、(16)、(17) 的入射尾界，先取紧集极限，再令 $V\to-\infty$，得
$$
 q-z\longrightarrow I=-\chi+iL_*,\qquad r_1\longrightarrow r_* .
$$
这里 $\mathcal T/\eta\to z$，一阶修正趋于 $-G/4$，二阶修正除以 $\eta$ 后在左尾为 $O((L_*+|V|)^{-1})$。

于是极限恰是[单次通过第 5 节](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/SinglePass.md)的散射方程。为说明非零因子，写 $g=u+iv,\ H_1(q)=3G(V)/4$。直接代入得
$$
 z_q=(1-H_1/z)^{-1},\qquad (\log r_1)_q=H_1'/(z-H_1).
$$
对 $\mathcal E/\sqrt\eta$ 的微分取极限，两个贡献是
$$
 d(p r_1)+\frac{Y_*}{c}\frac{r_1g}{p r_1-C_*G/p}\,dV .
$$
因 (12) 的 $t_0^2$ 正好约去，$t_0\to0$ 时第二项仍在。按[能量散射第 1 节](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/EnergyScattering.md)的换元，它的全程积分（包含前面的全微分）为
$\sqrt{4C_*r_*/3}\,\mathcal J(I)$，开方由入射支决定。沿 $q(V)$ 的曲线与沿实 $q$ 轴的计算相同，理由是两条路径间可用有界长度的短路径连接，$|z|\gtrsim L_*+|V|$，端点处相位误差趋零，能量原函数沿连接路径的变化为 $O(|V|^{-1/2})$。这里用上述两篇的解析延拓论证。

角动量用截面值 $J/t_0=-Y_+p_-/(2i)$ 计算。由[内层散射](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/InnerScattering.md)，出射振幅为 $r_*/F_{\rm sc}'(I)$。在 $|V|>V_0$ 的两端，(17) 对截面不变量给出 $O(1/V_0)$ 的误差，对能量在除以 $M_e$ 后给出 $O(1/\sqrt {V_0})$ 的误差，(13)、(14) 的端点修正也符合这些界。外区 (10) 和端点坐标的误差除以相应尺度后均趋零。因此沿参考参数收敛的子列，在 $0\le\chi\le P$ 上一致地有
$$
 \frac{B_e}{M_e}\to \sqrt{4C_*r_*/3}\,\mathcal J(I),\qquad
 \frac{B_j}{t_0}\to -\frac{Y_* r_*}{2i}\left(\frac1{F_{\rm sc}'(I)}-1\right).
 \tag{19}
$$
可以把初始轴角取为零。入射开方符号由同一正则逆支延拓决定，在 $\chi$ 区间上不变。紧集极限的唯一性来自给定入射渐近时的散射唯一性。对任意 $\chi$ 的收敛子列重复此论证便得到一致性。

由[首频的不变锥估计](README.zh.md)，两个括号外的非零乘数对应的散射函数在 $e^{i\kappa I}$ 处都有非零一次系数。乘以 $e^{i\kappa\chi}$ 积分恰好取出这个系数乘以 $e^{-\kappa L_*}$，移线的系数中该因子恰好消去。这证明 (7)。此处先固定很大的 $L_*$，再取极限，所以不要求匹配误差对于任意 $L_*$ 同时小于指数小量。

## 5　用反演消去零频

令 $z_0=(e,j/t_0)$，用 $|B|_M=\max_i|B_i|/M_i$。先在 $X$ 的固定小复条带内，参数在上述复域稍缩小处工作。第 2 节直接给 $\Delta z_0=O(\eta^2)$，$C=O(\eta)$。因此在连接两个参数的线段上 $|\mu|$ 相差的倍数为 $1+O(\eta)$，因为 $r/t_0^3$ 一致解析。由 (5)、(6) 和 Cauchy 估计，
$$
 \|\partial_{z_0}\bar B\|_M=O(\eta^{3/2}),\qquad
 \|\partial_{z_0}(B-\bar B)\|_M=O(|\mu|/\eta),\qquad
 |\partial_X B|_M=O(|\mu|).
$$
这些量在固定小复域中一致，$|\mu|\le \exp(-c_1/\eta)$。另一方面 $|\Delta z_0|\le 2|B|_M$。由 (4) 得
$$
 |B(X,z_0)+B(-X,z_0)|_M
       \le O(\eta|\mu|)+o(1)\big(|\bar B|_M+O(|\mu|)\big).
$$
此处也可只在实 $X$ 上使用 (4)，参数的复延拓由解析恒等式得到。尽管 $x=X-y/2$ 在复域上可能有很大的虚部，修正后的输入 $s$ 在图表内，反演后的入射相位恰为 $-X-C$，属于同一小条带。取均值吸收 $o(1)|\bar B|_M$，再取首频即得 (8)。

特别地，在每个实基点的 $e,j/t_0$ 半径为 $c_2\eta$ 的复邻域内，$|\mu|$ 可与基点值互换为同阶数。所有小余项因此可按这个尺度求任意固定阶的导数。下一篇需要的导数均在这些尺度之内，或直接对除掉 $\mu$ 的首频系数使用 (6) 的固定半径。

[下一篇说明如何沿轴比延拓同宿交点](Crossing.zh.md)。
