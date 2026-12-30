# 小转动下的可逆不变圆盘

本篇证明[全局形状定理](Envelope.zh.md)用到的扰动引理。动力系统有一个转角、两个慢变量。只在某一段轨道上控制平均方程会留下一个与周期成正比的误差。我们用横贯相空间的解析圆盘控制整个周期。圆盘经过圆形振子附近，故不需要一个远离圆形的假设。

## 1　引理

用 $J$ 表示平面逆时针四分之一转，$R_s=\exp(sJ)$，$C$ 表示对第一坐标轴的反射。对附加的实坐标 $E$，规定 $C,R_s$ 都不改变它。取圆盘 $|z|\le r$ 和紧区间 $I$，映射族在稍大乘积的固定复邻域上全纯，在实部上取实值，满足
$$
 \begin{split}
 T_0(z,E)&=(R_{\varepsilon\Omega(E)}z,E)+O(\varepsilon^2),\\
 C T_0 C&=T_0^{-1}.
 \end{split}                                                          \tag{1}
$$
这里 $0<\varepsilon\ll 1$，$\Omega$ 解析，$\Omega>0$ 且 $|\Omega'|$ 有正下界。逆只需在局部有定义，所有估计在固定邻域上一致。

取 $e\in I$，$\beta=\varepsilon\Omega(e)$。设对每个非零整数 $j$ 都有
$$
                    |e^{ij\beta}-1|\ge c_0\varepsilon |j|^{-4}.         \tag{2}
$$
则在充分小的 $\varepsilon$ 下，存在 $T_0$ 不变的解析圆盘。它在 $|z|\le r$ 及稍大的圆盘上为图 $E=h(z)$，且
$$
                       \|h-e\|_{C^1}\le C_0\varepsilon .               \tag{3}
$$
在圆盘参数中，限制映射恰为 $R_\beta$。更准确地说，所构造的嵌入在一个较大闭圆盘上满足共轭，像投影覆盖所需的闭圆盘。$C_0$ 和小量阈值对所有满足 (2) 的 $e$ 一致。

**周期轨道的推论。** 还设在同一实邻域上有 $C^1$ 扰动 $T_b$，$b$ 为小实数，$T_b-\mathrm{id}=O(\varepsilon)$ 在 $C^1$ 中成立，且
$$
 \|\partial_b T_b\|\le C\varepsilon,\qquad
               \partial_b (T_b)_E\le -c\varepsilon                     \tag{4}
$$
或一致取反向不等式。任何完全留在给定紧乘积中的周期轨道都满足
$$
                       \operatorname{osc} E\le C_1\varepsilon .        \tag{5}
$$
无需周期的上界。引理也不要求扰动后仍可逆。

先从圆盘证明推论。取 $c_0$ 充分小，对 $1\le j\le c_2/\varepsilon$，(2) 由 $\Omega$ 的上下界自动成立。对更大的 $j$，在 $e$ 区间中要删去的长度至多
$C(1+j\varepsilon)c_0 j^{-5}$，因为共振点个数是 $O(1+j\varepsilon)$，而 $j\beta$ 的导数绝对值至少是 $c j\varepsilon$。总删去长度 $O(\varepsilon^4)$。因此若有跨度大于 $2(C_0+1)\varepsilon$ 的轨道，可在两个极值中间放入一个满足 (2) 的圆盘，使轨道有点严格在它两侧。

定义有符号高度 $H(z,E)=E-h(z)$。$H(T_0(z,E))$ 对 $E$ 严格递增，在 $E=h(z)$ 时为零。这个零值用到稍大圆盘上的共轭。由 (3)、(4)，当 $b\ne0$ 时 $H(T_b(z,E))-H(T_0(z,E))$ 保持一个严格符号。因此轨道至多沿一个方向穿过图。周期轨道不可能同时位于两侧。$b=0$ 时两侧分别被保持。这样得到 (5)。

## 2　把可逆性写成奇偶性

以下给出圆盘的构造。平移 $d=E-e$，令 $L=R_{\beta/2}$，仍使它在第三坐标上为恒等。对映射 $y\mapsto y_+$，用中点和差定义函数 $F$，
$$
        x=\frac{L^{-1}y_++Ly}{2},\qquad
        L^{-1}y_+-Ly=\varepsilon F(x),\qquad x=(z,d).                  \tag{6}
$$
初始的中点参数化在稍小的固定域上可逆，这是因为它与 $L$ 在一阶导数中相差 $O(\varepsilon)$。交换两端再作 $C$ 保持映射的图，故
$F(Cx)=-C F(x)$。令 $F=(F^z,F^d)$，用 $f=F(\cdot,0)$ 表示在中面上的值，令
$$
                    (A,B)=\partial_d F(\cdot,0).
$$
初始 $f=O(\varepsilon),\ B=O(\varepsilon)$，且 $A=\Omega'(e)Jz+O(\varepsilon)$。例如忽略 (1) 的误差时，
$F^z=(2/\varepsilon)\tan(\varepsilon(\Omega(e+d)-\Omega(e))/2)Jz$。

变量 $z$ 始终为两个实坐标的复化，不转成极坐标。考虑比所需实闭圆盘更大的闭圆盘的复管状邻域，取欧氏距离定义的管宽，保持旋转和反射不变。函数范数为全纯上确界。在缩小宽度 $\sigma$ 后，任一固定阶导数的代价是 $C\sigma^{-p}$。下文 $K$ 表示这种形式的界，常数和固定指数可以在有限次估计后增大，均不含 $\varepsilon^{-1}$。

对标量 $v$ 与平面向量 $u$ 分别定义
$$
 \begin{split}
  \Delta v&=(v(Lz)-v(L^{-1}z))/\varepsilon,\qquad
  Mv=(v(Lz)+v(L^{-1}z))/2,\\
  \Delta u&=(L^{-1}u(Lz)-Lu(L^{-1}z))/\varepsilon .
 \end{split}
$$
记 $\mathcal P$ 为所有平面转动上的平均。对标量平均 $v(R_s z)$，对向量平均 $R_{-s}u(R_s z)$。在 $\mathcal P g=0$ 时，$\Delta h=g,\ \mathcal P h=0$ 唯一可解，且缩域后 $\|h\|\le K\|g\|$。这是因为转动作用的第 $j$ 项乘子为 $2i\sin(j\beta/2)/\varepsilon$，其逆由 (2) 控制。复转角 $|\operatorname{Im}s|\le c\sigma$ 仍留在原域，故傅里叶系数被 $C\|g\|e^{-c\sigma|j|}$ 控制。反射反交换 $\Delta$，因而右边若反对称，解就与 $C$ 交换。

反对称标量的 $\mathcal P$ 为零。反对称平面向量 $g$ 的投影为 $a(z)Jz$，$a$ 为转动不变的标量，且缩域后 $\|a\|\le K\|g\|$。事实上在实平面上由等变性和反射立即得到方向，在复邻域上有恒等式 $z\cdot \mathcal P g=0$，点积作双线性延拓。第二分量在 $z_1=0$ 上为零，故可除以 $z_1$ 得到 $a$。通过对第一变量沿直线积分其导数控制商，这条线段留在管状邻域。特别是圆心不产生小分母。对初始 $A$ 的投影系数，在一次固定的缩域后有 $a_A=\Omega'(e)+O(\varepsilon)$。

## 3　一次改换坐标

在当前域设 $F$ 有界，$A$ 有界，$|a_A|$ 有统一正下界，记
$\eta=\max(\|f\|,\|B\|^2)$。
构造与 $C$ 交换的改换 $H=\mathrm{id}+D$，
$$
                  D(z,d)=(u(z),v(z)+w(z)d).
$$
依次解
$$
     \Delta w=B,\qquad \Delta v=f^d,\qquad
     \Delta u=f^z+A Mv .                                               \tag{7}
$$
第一式取零平均解，第二式先取零平均解 $v_0$，再补上转动不变的
$$
                  v-v_0=-a_{f^z+A Mv_0}/a_A .
$$
这恰使第三式的投影为零。取第三式的零平均解。由第 2 节，经过缩域后
$$
             \|u\|+\|v\|\le K\eta,\qquad \|w\|\le K\sqrt\eta .           \tag{8}
$$
有限阶导数也有这种形式的界。

将 $y=H(\tilde y)$ 代入 (6)。设新差函数在 $x$ 处的值为 $l$，写
$$
 D^+=L^{-1}D\circ L,\quad D^-=LD\circ L^{-1},\qquad
 D_\pm=D^\pm(x\pm\varepsilon l/2).
$$
则精确的新方程是
$$
        l=F\big(x+(D_++D_-)/2\big)-(D_+-D_-)/\varepsilon .             \tag{9}
$$
它仍有反对称性。下面列出在小域上使用的估计，说明为什么无限次迭代不会损失 $\varepsilon$ 的幂。

用 $M_D=(D^++D^-)/2$，$\Delta_D=(D^+-D^-)/\varepsilon$ 表示未移动 $x$ 时的函数。由 (7)，
$$
           \Delta_D=(f^z+A Mv,\ f^d+B d).
$$
因此 (9) 右边在 $l=0$ 时为 $G(x)=F(x+M_D(x))-\Delta_D(x)$，与 $F$ 只差 $K\sqrt\eta$。右边关于 $l$ 的导数为 $O(K\sqrt\eta)$，因为分母被自变量的 $\varepsilon$ 抵消。设新函数为 $\tilde F$。只要各自变量留在较大域内，压缩映射给出
$$
                    \|\tilde F-F\|\le K\sqrt\eta .                      \tag{10}
$$

在 $d=0$ 时，$M_D=O(K\eta)$，第三分量正是 $Mv$。用 $F$ 的泰勒公式及 (7)，
$$
 G(z,0)= f + F_z(z,0) M_D^z(z,0)+(A,B) Mv
              -(f^z+A Mv,f^d)+O(K\eta^2) .
$$
这里 $F_z$ 指偏导数，大小至多 $K\eta$，故 $\|\tilde F(\cdot,0)\|\le K\eta^{3/2}$。还须控制新第三分量的法向导数。先有
$$
 \partial_d G^d(z,0)=B(1+Mw)-B+O(K\eta)=O(K\eta).
$$
求 (9) 关于 $d$ 的导数，先固定 $l$。由于 $l=\tilde F(z,0)$ 已经很小，这个偏导数与 $\partial_dG$ 的差是 $O(K\eta^{3/2})$，可由 $l$ 的偏导数再对 $x$ 求导得到。前两分量的总导数至多 $K$。在第三分量对 $l^z$ 求导时，来自 $F$ 的项包含 $F_z^d=O(K\eta)$ 或 $D_z^d=O(K\eta)$，差分项也只有 $D_z^d$。此处评价点的 $d$ 坐标分别为 $O(K\eta)$ 或 $O(K\varepsilon\eta^{3/2})$，故这些估计直接由 (8) 与泰勒公式成立。对 $l^d$ 的导数只需 $K\sqrt\eta$。把含新第三分量导数的项移至左边，得到
$$
      \|\tilde B\|\le K\eta,\qquad \tilde\eta\le K\eta^{3/2}.            \tag{11}
$$

## 4　域的选择与极限

为具体说明 (9) 的域，取第 $j$ 次迭代的平面管宽为 $s_\infty+s_0 2^{-j}$，其中 $s_\infty>0$，取 $|d|<d_0 2^{-j}=r_j$。固定 $s_0,d_0$ 足够小。每步的差额等分给有限次的缩域和求导。每个 $K$ 可以统一改成 $K_j=C\,2^{pj}$。令初值足够小，使
$$
          \eta_{j+1}\le K_j\eta_j^{3/2},\qquad \eta_0\le C\varepsilon
$$
的上界序列满足 $\sum K_j^m\sqrt{\eta_j}=O(\sqrt\varepsilon)$，$\sum K_j^m\eta_j=O(\varepsilon)$，其中 $m$ 取为覆盖各估计所需的任一固定大数。取负对数后是公比 $3/2$ 的递推减去一个关于 $j$ 的线性函数，故可满足。尤其 $K_j\sqrt{\eta_j}\ll r_j$。

更详细地，归纳保持 $F$ 的一阶导数一致有界。由 (10) 对变化量作一次缩域求导即可保持这个界，也保持 $A$ 及其投影系数与初始值之差至多 $O(\sqrt\varepsilon)$。由该一阶界，$|F|\le C r_j$。在用于 (9) 的稍小域上用 $|l|\le C' r_j$ 的球，$C'$ 取固定的大常数。则 $\varepsilon |l|$ 小于每次缩域差额的小部分，(8) 中的位移也满足同样条件。$G$ 至多为 $C r_j+K_j\sqrt{\eta_j}$，故 (9) 的压缩确在此球内进行。这完成对 (10)、(11) 及各步定义域的同时归纳。保留正的平面管宽而缩小第三坐标域，是因为只需要极限圆盘。

复合改换限制在 $d=0$ 后收敛到嵌入 $K(z)$。各改换的一阶偏离可求和，故复合的一阶导数有界。相继两个嵌入之差为 $O(K_j\eta_j)$，因为新加的最内层在 $d=0$ 的位移仅有 $u,v$。在保留的管内再缩小一次用 Cauchy 估计，得到 $K(z)-(z,0)=O(\varepsilon)$ 在 $C^1$ 中成立。复合在适当的嵌套域中有定义，由每步位移小于域差额保证。

在第 $j$ 步的中点公式中取 $x=(Lz,0)$，两端分别为 $(z,0)$ 和 $(R_\beta z,0)$ 加上 $O(\varepsilon\eta_j)$ 的误差。经前 $j$ 个改换复合后两端仍满足原方程，取极限即得
$$
                            T_0 K(z)=K(R_\beta z)
$$
其中第三坐标已平移回来。投影是恒等的 $C^1$ 小扰动，故给出 (3) 所需的图。证毕。

这是一个解析扰动引理。它允许两张相邻不变图之间有很复杂的动力学，既不把整个映射化成纯转动，也不假设存在全局第一积分。
