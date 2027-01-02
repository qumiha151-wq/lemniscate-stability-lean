# 高阶共振的系数估计

[二次范围的三图形定理](Quadratic.zh.md) · [一次通过的坐标和旧估计](Resonance.zh.md) · [相位平均](DiskReturns.zh.md)

本篇只做局部解析运算。目的是把[共振定理](Resonance.zh.md)中 $n\sqrt\epsilon$ 充分小的条件改成 $n\epsilon$ 充分小。写
$$
 \epsilon=\frac{n}{mP},\qquad l=\sqrt\epsilon,\qquad
        \zeta=e^{2\pi i m/n},\qquad (m,n)=1 .
$$
$\epsilon\downarrow0$，$n\ge2$。$n=1$ 已由原证明处理。下文的 $l$ 对应前稿的 $\ell$。约定 $C$ 表示与 $n,m$ 无关的正常数，允许依赖固定解析邻域和一致界。记 $\partial g_i=g_{i+1}-g_i,\ \partial^-g_i=g_i-g_{i-1}$。

问题在于第 $n$ 阶才出现允许的非零谐波。把每一阶都同最初的近似比较，会把一个小偏差累加 $n$ 次。这里利用反演给每一阶选择实方向。先证明实际系数沿这个方向为正，再用实际的大小估计下一阶。两个相反频率混在一起时，另需第 4 节的路径估计。

## 1　正系数的两个乘积

取
$$
 d_h=|1-\zeta^h|^2\quad(n\nmid h),\qquad d_h=1\quad(n\mid h).
$$
整倍处的 $1$ 只用于比较级数，真实方程在该处用均值线性化。$16/n^2\le d_h\le4$ 对非整倍成立。每个完整的模 $n$ 区间满足
$$
                  \prod d_h=n^2,\qquad
          \prod \max(1,d_h^{-1})\le 4^n .                            \tag{1}
$$
第一式由 $(z^n-1)/(z-1)$ 在 $1$ 的值给出。

以下系数只取至所需次数，最多 $3n$。写 $\preceq$ 表示逐系数取绝对值后小于等于右边的非负系数。设
$$
       H=T\exp B,\qquad B_0=0,\qquad
       a H_h\le d_h B_h\le b H_h,\qquad
       P_h=H_h/\sqrt{d_h},\quad h\ge1 .
$$
此处 $P(T)$ 是级数，与振子周期区别使用。$a,b$ 是固定正常数。若只用到次数 $j$，不等式只要求到 $j-1$。有
$$
 \begin{split}
                H^2&\preceq(8/a)H,\qquad HB\preceq 3n H,\\
                HP&\preceq ( \sqrt{24n}/a )H .                     \tag{2}
 \end{split}
$$
确实 $(h-1)H_h=\sum_{p=1}^{h-1}pB_p H_{h-p}$。由 $B_p\ge a H_p/4$ 和求和对称性，右端至少为 $ah(H^2)_h/8$，也至少为 $(BH)_h$。最后
$(HP)_h^2\le (H^2)_h (HB)_h/a$ 即可。

常用的推论有
$$
 H P^j\preceq (C\sqrt n)^jH,\quad
 P^j\preceq C n (C\sqrt n)^{j-1}H\ (j\ge1),\quad
               B\preceq Cn^2 H .                                    \tag{3}
$$
第二式先用一个 $P\preceq Cn H$。若 $H$ 在末阶 $n$ 处只用作带一个首因子 $T$ 的源项，就不需要 $B_n$ 的下界。另有
$$
  \sqrt{d_h}\,[T^h]P^j\le j[T^h](H P^{j-1}),\qquad n\nmid h,\quad h<n,       \tag{4}
$$
由 $|1-\prod z_i|\le\sum |1-z_i|$ 对单位复数成立，可把一个差分分配到任一因子。这一步给相位行的余项多保留一个差分。

### 固定的比较级数

以 $H^0=T\exp B^0$ 表示 $d_h B_h^0=H_h^0$ 的解，写 $A_h=H_h^0$，另约定 $A_0=1$ 仅作数值使用。真实正级数满足上述 $a,b$ 双侧界时，归纳得
$$
                   a^{h-1} A_h\le H_h\le b^{h-1} A_h .                \tag{5}
$$
这是把 $T$ 分别换成 $aT,bT$ 后除以 $a,b$。此外 $A_h\ge4^{1-h}$，由 $H_h^0\ge B^0_{h-1}$。需要控制相邻项的反向比较，即
$$
            A_p A_q\le 8 A_{p+q},\qquad A_{j+1}\le e^{C n} A_j
                           \quad (p+q,j+1\le3n).                    \tag{6}
$$
第一式是 (2)。为证第二式，反复展开 $T\exp B^0$。$A_h$ 是 $h$ 个顶点的有序有根树的权之和。每个顶点有因子 $1/k!$，$k$ 为儿子个数，每个非根顶点还有 $1/d_p$，$p$ 是该顶点下含它本身的子树大小。删掉最左端的一个叶。因子 $1/k!$ 在删除后只会增大。除了删掉的叶，只有其到根的路径会改变分母，而沿该路径子树大小严格递增。原权除以新权至多为 $4^h$ 乘这条路径上 $\max(1,d_p^{-1})$ 的乘积。由 (1) 至多为 $e^{C n}$。向给定小树插回一个叶有至多 $2h$ 种选择。求和得 (6)。同样由树的个数至多指数增长和 $1/d_p\le n^2$，有 $A_h\le (C n^2)^h$。

## 2　要估计的方程

下面使用[共振稿 (1)、(2)](Resonance.zh.md)。为明确输入，逐项列出分析中需要的结构。均值解 $(e_m,j_m,\beta_m,\Lambda_m)$ 记为基点。$\beta$ 是旋转参数除以 $\epsilon^2$，$\Lambda$ 是角动量行的公共增量。时间列为 $s_i=s+i a_0+\sigma_i$。令 $x,y$ 为两个独立复变量，置 $x=l T$。定义
$$
 u_i=(e_i-e_m)/l^2,\quad v_i=(j_i-j_m)/l,\qquad
 W_i=-i\kappa(\sigma_i-S(e_i,j_i)+S_m)/l^2,\qquad
 V_i=T\zeta^i\exp W_i ,
$$
其中 $S(e,j)=p(e)/2+i r(e,j)$，$p$ 是实仿射函数，$p'>0$，$r$ 在实参数上实值。$X_i=l V_i$。另一侧的变量为
$$
             y\,\zeta^{-i}\exp(-W_i-2\kappa(r(e_i,j_i)-r_m)/l^2) .   \tag{7}
$$
这里 $r_m=r(e_m,j_m)$。以上两个相位公式来自共振稿的 $X_i$ 和共轭侧。先以实基点工作。

**基本输入。**

1. $n$ 个站点的方程为前向差分等于单站增量减去规定的公共量，另加 $\langle\sigma\rangle=0,\ \langle j\rangle+\Lambda/2=j_0$。单站增量只通过 $X_i$ 和 (7) 读入外部变量。平均部分、上下两侧各是[共振稿 (1)](Resonance.zh.md)的解析函数，固定复域上有该式的界。$p(e)=\pi e/(2\omega)$。均值的作用量增量和固定阶导数为 $O(l^4)$，$\Lambda_m=O(l^4)$。把能量均值行除以 $l^4$ 后，均值逆有界。在 $T=y=0$ 的各种未缩放变量和已缩放变量之间，均值逆至多变化 $\epsilon^{-1}$ 的固定次幂。
2. 所有未知的解析解在 $|T|,|y|\le\epsilon^{K}$ 内有多项式界。循环移标使 $T^h y^k$ 在站点 $i$ 处的系数带 $\zeta^{(h-k)i}$。公共变量只在 $n\mid h-k$ 时出现。第 4 节只需到 $3n$ 阶。
3. 在实际相位 $x=\mu e^{-i\kappa s/\epsilon}$，$y=\mu e^{i\kappa s/\epsilon}$，$\mu$ 为正、$\mu\le e^{-\gamma_0/\epsilon}$，真实系数服从反演。对实 $s$，$s\mapsto-s$ 时 $\sigma_i\mapsto-\sigma_{-i},\ e_i\mapsto e_{-i},\ j_i\mapsto j_{-i}+\Lambda$，$\Lambda,\beta$ 都变号。后三个数 $\gamma_0,p',\kappa$ 固定为正。以下用 $\gamma_0$ 写的指数常数可以减小。

**纯 $T$ 方程。** 在 $y=0$ 且公共变量固定为基点时，写
$$
 \begin{split}
 \partial u_i&=A V_i+V_i P_1(l V_i,l^2u_i,l v_i)+l^2 Q_1(l^2u_i,l v_i),\\
 \partial v_i&=B V_i+V_i P_2(l V_i,l^2u_i,l v_i)+l^3 Q_2(l^2u_i,l v_i),\\
 \partial W_i&=i\kappa p' u_{i+1}+G_i .                               \tag{8}
 \end{split}
$$
$A=A_m,\ B=B_m$ 为共振稿中模有正上下界的两个首频，和比较级数的字母由上下文区分。$P_i,Q_i$ 在固定复域有界解析，常数项为零。$G_i$ 是
$(l V_i,l^2u_i,l v_i,l^2u_{i+1},l v_{i+1})$
的有界解析函数，常数项为零。第一、二式只用两侧增量的阶数。第三式来自共振稿 (7)，把 $S(e_{i+1},j_{i+1}+\Lambda_m)-S(e_{i+1},j_{i+1})$ 除以 $\epsilon$ 后仍为有界解析函数，因 $\Lambda_m=O(l^4)$。若不愿在右边用下一站的变量，可以用前两行代入。凡 $h<n$ 的纯 $T$ 系数都准确满足 (8)。

令 $G$ 为第三行余项，定义
$$
                 W^c_i=W_i+G_i/2,\quad
                 Q_i^{\,c}=-\partial^-\partial W^c_i .
$$
在非均值模上，
$$
 Q_i^{\,c}=-i\kappa p'\partial u_i-\partial^-G_i
                         -\tfrac12\partial^-\partial G_i .            \tag{9}
$$
故在次数 $h<n$ 时，$G$ 对该行的贡献有上界 $2\sqrt{d_h}|G_h|$。所有模数估计可只看第零站。


## 3　沿一个方向的估计

以下取 $T=\lambda t$，实数 $\lambda$ 的模有固定上界，级数比较都用 $t$。变量 $t$ 在本篇不表示轴比。设 $H=t e^B$ 满足第 1 节的条件。记
$$
 V_i^c=T\zeta^i\exp W_i^c,\qquad
               C_*=-i\kappa p'A_m,\qquad \eta=l\sqrt n.
$$
取 $\eta$ 充分小。以下估计每次只要求 $V_i^c\preceq K H$ 到正在计算的阶数，$K$ 固定。对 $h<n$ 有
$$
 \begin{split}
       u,v &\preceq L P,\qquad V-V^c\preceq C\eta H,\\
       \partial u-A_m V^c,\ \partial v-B_m V^c &\preceq C\eta H,\\
       \sqrt{d_h}|G_h|&\le C l H_h,\qquad
       |d_h W^c_h-C_* V^c_h|\le C\eta H_h .                         \tag{10}
 \end{split}
$$

为证明，假设低阶已有界。$V^c_h,V_h$ 只用到前一阶的相位。由 $V=V^c e^{-G/2}$，后面的指数减一可用
$\sum_{j\ge1}(C l P)^j$ 控制。这里用 $H\preceq 2P$，并在低阶使用 $V\preceq(K+1)H$。乘以 $KH$ 后由 (3) 即得第一行对 $V$ 的界，并保持 $V\preceq(K+1)H$。在 (8) 的前两行，含 $V$ 的其余各项可作同样估计。无 $V$ 的余项有界于
$$
           C l^2\sum_{j\ge1}(C l P)^j \preceq C l^3 n H .
$$
取 $L$ 大于两个首系数模的上界乘 $2(K+1)$ 再加 $2$。暂将本阶 $u,v$ 也限制在第一行的界中，以上各项除以 $\sqrt{d_h}$ 后给出严格更小的界。当前阶未知只经均值函数的一阶导数进入，收缩系数至多 $C n l^3$。故这一步归纳成立。各常数可先依赖 $L,K$，再让 $\eta$ 足够小。

此时 $G$ 由同一几何级数控制。乘以 $\sqrt{d_h}$ 后用 (4)，第 $j$ 项有界于 $j (C l)^j(C\sqrt n)^{j-1}H_h$。由 (9) 得 (10) 的最后一项。第 $n$ 阶不能解差分，但仍可在系数方程中先把本阶未知置零，估计增量的源项，见第 5 节。

先作一次不要求相位信息的应用。令 $H=H^0$，取固定的充分小 $\lambda>0$。由 $|W^c_j|\le B^0_j$ 对 $j<h$ 成立，得 $|V^c_h|\le\lambda A_h$，(10) 保持 $|W^c_h|\le B^0_h$。同样 $|W_h|\le 2B_h^0$。再把 $\lambda$ 缩小一半，可使
$$
      W\preceq B^0,\qquad T\exp W\preceq H^0,\qquad
                         u,v\preceq C P^0                             \tag{11}
$$
在全部纯 $t$ 次数 $1,\ldots,n-1$ 上成立。$P^0_h=A_h/\sqrt{d_h}$。此处和第 4 节求界时的固定缩放，恢复原变量只损失每阶一个固定常数。

## 4　反方向的影响

把 $W,u,v,\beta-\beta_m,\Lambda-\Lambda_m$ 看成 $(T,y)$ 的解析函数。对总次数 $1\le h+k\le3n$，这五个量及 $\sigma$ 的 $T^h y^k$ 系数的模都至多为
$$
             A_h\,\epsilon^{-C(k+1)}
                  \exp\{C n(k+1)+C k\sqrt n/l\}.                    \tag{12}
$$
关键在于 $k$ 可以远小于 $h$。对所有系数都直接用解析半径会得到 $\epsilon^{-C(h+k)}$，不足以给出所需范围。

### 方程和单个乘积

使用 (11) 的缩放。以 $L(t)$ 表示五列中纯 $t$ 且次数小于 $n$ 的部分，常数项均为零。写未知量为 $L+Z$。把在原点的常系数线性化留在左端，其余部分在 $L$ 处对 $Z,y$ 展开。对第 $i$ 站，所有运算只用相邻站、公共未知及归一化平均。先用两个作用量方程把 $d_e^-,d_j^-$ 在时钟式中换成相邻站之差，另加相应的公共量和负的另一侧增量。再作 $W$ 变换。这样在 $y=0$、公共量不变时正好得到 (8)，含 $y$ 的新增项均通过 (7) 及其解析函数进入，至多还乘固定次的 $\epsilon^{-1}$。均值约束中直接恢复
$$
   \sigma_i=i l^2 W_i/\kappa+S(e_i,j_i)-S_m ,
$$
右边 $i$ 在系数中表示虚单位。

设某项是 $t^p y^q$ 乘以 $Z$ 的 $j$ 个分量（允许移标）。下述界已计入选择分量的指数开销。只需 $p\le 3n$。

* 对 $q=0,\ j\ge1$，若没有公共未知量作为因子，也不在均值约束行，系数至多为 $C^{p+j+1} A_p$。确实，$W$ 除了线性项外只在 $V$ 中出现，故对 $W$ 求导仍保留 $T e^{W_L}$，由 (11) 给出 $H^0$ 因子。其余乘积由 $(C l P^0)^d$ 控制，用 (3) 求和。若无此 $H^0$ 因子，至少有一次对 $u,v$ 的微分，给出因子 $l$。非常数部分由
$$
               C l\sum_{d\ge1}(C l P^0)^d\preceq C l^2 n H^0
$$
控制。可在解析函数的固定小复域中同时估计所有 Taylor 余系数，故求 $j$ 阶系数只需计入 $C^{j+1}$。常数项直接有界。$\partial W$ 一行中不带小因子的 $u$ 项是线性的。
* 在其余情形，容许上述界另乘
$$
          \epsilon^{-C(q+j+1)}
                    \exp\{C q n+C q\sqrt n/l\}.                       \tag{13}
$$
给出这个估计的细节如下。式 (7) 中除去 $y$ 和单位因子后，$q$ 次幂在 $L$ 处的绝对级数由
$$
   \exp\left(q B^0+\frac{Cq}{l}\frac{P^0}{1-C l P^0}\right)
$$
控制，因 $r$ 的增量至少带一个 $l$。将此式乘 $H^0$，(2)、(3) 说明在截断级数中每乘一次指数的自变量只花 $Cq(n+\sqrt n/l)$。对指数求和即得 (13) 的指数项。如果前面没有 $H^0$，对非常数项先取出一个因子，用 $B^0\preceq Cn^2 H^0,\ P^0\preceq Cn H^0$，只多花多项式代价。普通解析因子用上述几何级数界，若没有前置 $H^0$ 也仅多花一次多项式。对 $Z$ 的微分可先令其各个分量在 $\epsilon^{K'}$ 的小复圆上，$K'$ 固定充分大。取出 (7) 的常数指数时损失至多 $e^{Cq}$，增量中的 $P^0$ 和 $B^0$ 界仍成立，再由 Cauchy 估计恢复系数。这里以第 $i$ 站的有限个分量为变量，逐站取平均不增加代价。均值行的缩放及两作用量、时钟的不同归一化也只花固定次幂。

常系数逆在 $n\nmid h-k$ 的频率上只花 $C/d_{h-k}$。由 (8) 的线性化，作用量块为前向差分加 $O(l^3)$，逆范数至多 $C/\sqrt{d_{h-k}}$。相位块再解一次差分，得所需界。没有公共变量及均值约束。$n\mid h-k$ 的频率上用第 2 节均值逆，花 $\epsilon^{-C}$。移标因子模为一，因而无需对站点数再作求和估计。

### 逐项消元的总开销

计算 $[t^h y^k] Z$，将左端的常系数逆作用到右端，再逐次代入，得到有限的有序有根树。每个顶点带 $(p,q,j)$，有 $j$ 个儿子，$p,q$ 在全树的和分别为 $h,k$。$p=q=0,j=1$ 的项已移至左端。$j=0,q=0$ 时必须 $p\ge n$，因为 $L$ 解出了所有低阶。于是：

1. 叶至多 $k+3$ 个。至少有两个儿子的顶点至多 $k+2$ 个，这些顶点的儿子总数至多 $2(k+2)$。一元顶点至少耗去一次次数。故总顶点数为 $O(h+k+1)$，树形、次数分配、分量选择等合计至多 $C^{h+k+1}$ 种，次数分配可用弱组合计数。由 (6)，全树的 $A_p$ 乘积至多 $C^{h+k+1}A_h$。
2. 剩余的一元且 $q=0$ 的顶点组成 $O(k+1)$ 条链。沿每条链自下而上，子树的两次数之差严格递增，且在 $[-3n,3n]$ 中。所以每条链的非均值逆所花乘积由 (1) 界于 $e^{C n}$，均值逆至多用七次。其余顶点每次花多项式即可。
3. 只有输出在均值频率时才有均值约束行，公共量作为输入也要求相应儿子的输出在均值频率。因而沿一元链这两种例外都只出现有界次。对全树需要 (13) 的顶点，$q+j+1$ 总和为 $O(k+1)$。其中指数项只由 $q$ 产生，$\sum q=k$。

三条合并得到 (12)。对 $\sigma$，只需在根部增加一次解析函数的代入，不用常系数逆，根部的儿子数仍至多叶数。纯低次的 (11) 已满足 (12)。恢复 $T$ 即告完成。

### 从系数到真实相位

令 $\mathcal F_h$ 表示实相位中 $e^{-i h\kappa s/\epsilon}$ 的系数。存在固定 $\gamma>0$，只要 $n\epsilon\le c_0$，其中 $c_0$ 充分小，对于上列任一量 $g$ 及 $1\le h\le n$ 都有
$$
       (l/\mu)^h\mathcal F_h(g)
              =[T^h y^0]g+O(e^{-\gamma/\epsilon}) A_h .              \tag{14}
$$
确实，次数不超过 $3n$ 的其余项用 $(h+k,k),\ k\ge1$ 代入 (12)，同时乘 $(\mu^2/l)^k$。用 (6) 得 $A_{h+k}\le e^{Cnk} A_h$。因 $n\le c_0/\epsilon,\ \sqrt n/l\le\sqrt{c_0}/\epsilon$，可先选小 $c_0$，再令 $\epsilon$ 充分小，使这些项按 $e^{-\gamma/\epsilon}$ 的幂次求和。总次数大于 $3n$ 时用第 2 节的解析半径即可。此时剩余的 $\mu$ 的幂次至少是总次数的三分之二，足以支付所有多项式损失和 $A_h^{-1}\le4^{h-1}$。同理对只有 $n$ 的整倍频的两公共变量，所有 $|h|\ge2n$ 的谐波之和，在角变量 $n\kappa s/\epsilon$ 中连同两阶导数，都为
$$
                  O(e^{-\gamma/\epsilon}) A_n(\mu/l)^n .
$$
这里直接用总次数至少 $2n$ 即可。下文固定倍数地改变 $T$ 的尺度、用 (5) 代替 $A_h$ 时，至多要付出 $e^{C n}$，可以预先缩小 $c_0$ 及 $\gamma$ 保持 (14) 的精度。

## 5　反演、每阶正性和最后的两个零点

在 $1\le h<n$ 上由 (14) 及实际反演，纯 $T$ 系数中的 $u_h,v_h$ 是实数，$\sigma_h$ 是纯虚数，均允许 $O(e^{-\gamma/\epsilon})A_h$ 的误差。事实上只看第零站即可，$j$ 的额外平移 $\Lambda$ 没有这些谐波。$r(e,j)$ 的纯系数也是实的到同样精度。为核对最后一句，在 (11) 的尺度上，复共轭前后的差含有一个上述误差因子，余因子由 $(1-C l P^0)^{-1}$ 的固定次幂控制，使用 (3) 后再恢复尺度。

因 $p$ 实仿射，利用 (8) 得
$$
 \overline{W_h}=W_h-i\kappa p'u_h+O(e^{-\gamma/\epsilon})A_h
               =\zeta^{-h}(W_h+G_h)+O(e^{-\gamma/\epsilon})A_h .
$$
这说明取 $G/2$ 的用意。设 $\delta^2=\zeta$，则
$$
        W_h^c=\tfrac12(W_h+\zeta^h\overline{W_h})
                                 +O(e^{-\gamma/\epsilon})A_h,\qquad
        \delta^{-h} W_h^c=b_h+O(e^{-\gamma/\epsilon})A_h,             \tag{15}
$$
其中 $b_h$ 为实部。以上等式对 $T=\lambda t$ 后的系数仍成立，$\lambda$ 为固定有界实数，可依赖参数。

令 $|\lambda|=1/|C_*|$，以下取 $t$ 系数。第 1 阶的 (10)、(15) 说明 $\lambda C_*/\delta$ 的虚部为 $O(\eta)+O(e^{-\gamma/\epsilon})$，而模为一。选 $\lambda$ 的符号使实部为正。取
$$
      B(t)=\sum_{h=1}^{n-1} b_h t^h,\qquad H=t\exp B .
$$
证明
$$
         \tfrac12 H_h\le d_h b_h\le 2 H_h\qquad(1\le h<n).             \tag{16}
$$
假设已证至 $h-1$ 阶。由 (15)、(5) 及 $\lambda$ 的取法，
$$
             V^c_h=\lambda\delta^{h-1} H_h(1+O(e^{-\gamma'/\epsilon})).
                                                                         \tag{17}
$$
这里及以下 $\gamma'>0$ 可略减。详细地，在 $W^c$ 中将变量旋转为 $\delta^{-1}t$ 后，至 $h-1$ 阶的误差由 $e^{-\gamma/\epsilon} A_j$ 控制。由 (5) 换成 $H_j$ 时至多乘 $2^n$，取小 $c_0$ 即可。展开误差的指数减一，乘 $H$，反复用 (2) 的第一式，即得 (17)，并给出 (10) 的输入界。将 (10) 最后一式乘 $\delta^{-h}$ 并取实部，
$$
 d_h b_h =\left(\operatorname{Re}(\lambda C_*/\delta)
                     +O(\eta)+O(e^{-\gamma'/\epsilon})\right) H_h .
$$
这就完成归纳，包括 $h=1$ 的起步。注意允许 $H_n/A_n$ 与一相差很大。只要每阶的相位都留在实方向，误差就无须在 $n$ 次计算中累加。

### 均值的两个量

(17) 在 $h=n$ 仍成立。记 $D_*=\lambda\delta^{n-1}H_n$。在 $\sigma,e,j,\beta,\Lambda$ 的原方程中把本阶未知先置零，记三个增量的本阶源项为 $s_n,e_n,j_n$，有
$$
         s_n=O(lH_n),\quad
         e_n=l^2 D_*(A_m+O(\eta)),\qquad
         j_n=l D_*(B_m+O(\eta)).                                     \tag{18}
$$
后两式由第 3 节的作用量行估计直接得到，毋须除以 $1-\zeta^n$。时钟行的非零频含 $lV$，其余因子用 $(1-C l P)^{-1}$ 控制。均值去掉 $\tau-p(e)$ 后为 $O(l^2)$ 的解析函数，正次部分至多花 $C l^3 n H_n\le C l H_n$。这里的 $P$ 在第 $n$ 阶可只取低阶项，$V_n$ 则保留。

记 $h_\beta=\partial_\beta(l^{-4}\bar d_e)$。由[三图形稿第 2 节](ThreeFamilies.zh.md)，它的模有一致正下界，而且此行的 $e,j$ 偏导指数小。均值逆给本阶所有未知以 $H_n$ 乘 $\epsilon^{-1}$ 固定幂的上界，故能量行单独解出 $\beta$ 的本阶系数。角动量行如[共振稿 (13)](Resonance.zh.md) 消去均值未知，得
$$
 \begin{split}
   [t^n y^0]\beta&=- D_* (A_m+O(\eta))/(l^2 h_\beta),\\
   [t^n y^0]\Lambda&=l D_*(B_m+O(\eta)).
 \end{split}                                                         \tag{19}
$$
第二行的消元修正仅 $O(l^2 H_n)$，因 $D(l^{-4}\bar d_j)(DM)^{-1}$ 一致有界。选小 $\eta$，两项的括号都有正的模下界。

由 (14)，在实际相位中两式再乘 $(\mu/(l\lambda))^n$ 即为首频，允许相对指数小误差。由奇性，两列的首频各给一个实正弦项，均值为零。更高谐波连同前两阶导数相对于首振幅均指数小。因此每一列在一个相位圆上都恰有两个简单零点，位于 $n\kappa s/\epsilon=0,\pi$。在这两个零点上
$$
    \beta_s\ne0,\quad 0<|\Lambda_s|\le C l^3|\beta_s|,\quad
                     \beta_s(0)\beta_s(\Delta/(2n))<0.                \tag{20}
$$

以上证明中取常数的次序为先取紧区间及一次通过估计的固定解析域，再取 (10) 的 $L$ 及 (11) 的缩放，取 (12) 所需的常数，最后取 $c_0$ 和 $\epsilon$ 的上界。所有依赖 $\eta$ 的小量只需 $\eta^2=n\epsilon\le c_0$。

[回到几何结论](Quadratic.zh.md)
