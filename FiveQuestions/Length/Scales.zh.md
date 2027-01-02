# 从半单位换向到全部曲率零点

[长度问题](README.zh.md) · [零点等价定理](Defect.zh.md) · [六次换向的分界](Six.zh.md)

令 $X$ 为闭合平面浸入的光滑自由弹性流，写
$$
 \rho=(1+2t)^{1/4},\quad\tau=\log\rho,\quad dx=ds/\rho,\quad
 q=L/\rho,\quad u=\rho k,\quad f=2u_{xx}+u^3,\quad v=uf-1.
$$
在每一时刻，沿参数圆依次记录 $u\ge1/2$ 和 $u\le-1/2$ 两类样本，忽略其他值，并将相邻同号样本并组，包括首尾。记 $n$ 为组数，若只出现一种或没有样本则记零。这是[一次换向](Passage.zh.md)的 $n$。在紧时间区间上它有界且可测。与要求严格不等号的版本相比，下文也适用于较小的严格计数，见第 5 节。

**定理。** 以下三个条件等价，都只需在时间尾部成立。

1. 每圈全部曲率零点按重数计一致有界。
2. $n$ 一致有界。
3. $\sup_b\int_b^{b+1} n^{3/2}\,d\tau<\infty$。

所以第 3 条足以使用[圆周分布、长度和角速度公式](CircleLaw.zh.md)。这些结论适用于在半单位之间有许多小幅过零的曲线。此前[零点等价定理](Defect.zh.md)只允许充分小的高度。这里固定的高度与[自相似解的开弧分类](../Circular/Switches.zh.md)一致。

记
$$
 d=(|u|-1)^2,\quad e=(f-u)^2,\quad D=\int(d+e),\quad
 H=\int(1+u^2),\quad P=f^2-uf-u^2+1.
$$
空间积分默认取一圈。证明的关键是构造一个量 $A$ 使
$$
 \int d\le A\le C D,\qquad \dot A+c(A+D)\le C n^{3/2}.                    \tag{1}
$$
由 (1) 的积分形式立即有第 3 条推出 $\int d$ 一致有界。由[零点等价定理第 4 节](Defect.zh.md)得到第 1 条，其中已经处理周期的下界、统一解析性和高重零点。其余蕴含直接成立。这里给出 (1) 的证明。重点是同时使用一组相差二倍的长度，只对一个窗口估计少数符号的质量，会把小幅反向误读成大幅换向。

## 1　选取符号和估计大曲率部分

在每对相邻异号组之间选一处切点，共 $n$ 处。取分段常数 $\sigma=\pm1$ 为本组符号。$n=0$ 时取唯一的符号，无样本时任意取一个。除了切点外，
$$
             \sigma u\ge-1/2,\qquad |u-\sigma|^2\le9d .
$$
用 $G_r$ 表示与切点相距至多 $r$ 的集合。无切点时它为空。我们用到两个界
$$
 \begin{aligned}
 \int_{G_r}(1+u^2)&\le \epsilon D+C_{r,\epsilon} n^{3/2}
                         &&(r>0,\ \epsilon>0),\\
 \int_{\{ |u|\ge2\}\setminus G_1}|u|^3&\le C(D+n^{3/2}).              \tag{2}
 \end{aligned}
$$

第一式只需 $n\ge2$。沿用[零点等价定理第 3 节](Defect.zh.md)的应力 $S=(u^4+4u_x^2)^{1/2},\ H_*=\max S$。其中 (10) 的覆盖证明对半单位仍有效。确实，按 $\sqrt S$ 放大后，无外力振子在固定长度内达到 $\pm1$。对 $S\ge b_0$，只要 $b_0$ 足够大，比较给出的两个异号样本放回原尺度就都严格超过半单位。故
$$
 H_*\le C(1+n+(nD)^{2/5}),\qquad
 \int_{\{S\ge b_0\}}u^2\le C n\sqrt{H_*}+C b_0^{-2}D .
$$
若周期太短而不能作该覆盖，直接用同文 (9) 及 $\int f^2\le2D+2\int u^2$，得到 $\int u^2\le \epsilon D+C_\epsilon$。其余情形用 $|G_r|\le2rn$，并对 $n^{6/5}D^{1/5}$ 用 Young 不等式，先取 $b_0$ 大，即得所需。

取周期截断 $0\le\zeta\le1$，在 $G_{1/4}$ 为零，$G_1$ 外为一，二阶导数有绝对上界。可将 $G_{1/2}$ 的补集指示函数与支撑在 $(-1/4,1/4)$ 的光滑单位质量核卷积。由
$$
 P-2\sigma u_{xx}=(f-(u+\sigma)/2)^2+(\sigma u-1)^2(\sigma u+3/4)
$$
知第二式左端至多为 $C\int\zeta(P-2\sigma u_{xx})$。用 $|\int P|\le C D$（[零点等价定理第 2 节](Defect.zh.md)），将 $u$ 的两阶导数转移给 $\zeta\sigma$。余项至多为 $C\int_{G_1}(1+u^2+f^2)$，由第一式即得第二式。

## 2　角度差的平方和

写 $m_R(z)=\frac1{2R}\int_{z-R}^{z+R}u$，在周期提升上积分。设 $1\le a\le2,\ 0\le b\le1$，记
$$
 J_{R,a,b}(z)=\frac1{aR}\int_{z-baR}^{z+(1-b)aR} u.
$$
取有限个尺度 $R_i=2^i R_0,\ 0\le i<l$，令 $R_*=R_{l-1}$。有与 $a,b,l,q$ 无关的估计
$$
  \sum_i\|J_{R_i,a,b}-m_{R_i}\|_2^2 \le C(D+R_* n).                   \tag{3}
$$

把输入写成 $u-\sigma$ 和 $\sigma$。后者只在 $G_{2R_i}$ 内产生差，逐项平方积分后按几何级数求和即可。前者平方积分至多为 $9D$。两个平均算子的差在频率 $\xi=2\pi j/q$ 上的乘子，零频时为零，其他频率时模长至多为
$$
                       C\min\{R_i|\xi|,(R_i|\xi|)^{-1}\}.
$$
第一界是从指数中减去一，第二界直接对指数积分。平方后按 $R_i|\xi|\le1$ 和 $>1$ 分两段求和，均为有界几何级数。用 Parseval 等式就得 (3)。这是证明中唯一用到多个尺度的地方。

## 3　时间微分

取非负光滑核 $\chi_R(r)=R^{-2}\chi_0(r/R)$，支撑在 $(R,2R)$，$\int r\chi_R=1$。另取 $0<\delta<1/4,\ K>8$。令 $\psi_R(t)=R\psi(t/R)$，其中 $\psi$ 为光滑偶函数，满足
$$
 0\le\psi(t)\le\min(|t|,2K),\qquad \psi(t)=|t|\quad(\delta\le|t|\le K),
 \qquad |\psi'|\le C,\qquad|\psi''|\le C/\delta .
$$
可取在 $|t|\le\delta/2$ 和 $|t|\ge 2K$ 处为零的截断。令
$$
 j(x,r)=\int_x^{x+r}u,\qquad
 B_R=\int dx\int_0^\infty\chi_R(r)\psi_R(j(x,r))\,dr,\qquad
 \bar B=l^{-1}\sum_i B_{R_i}.
$$
由[零点等价定理第 1 节](Defect.zh.md)的双端点求导公式，
$$
       \dot B_R=\int(P_R v+Q_R f+W_R uf).
$$
其中 $P_R$ 与 $\dot H$ 的被积函数 $P$ 不同。具体地，省略 $\chi_R,\psi_R$ 的下标，有
$$
 P_R(z)=\int_0^\infty\left[\chi(r)
      (\psi(j(z,r))+\psi(j(z-r,r)))+\chi'(r)\int_{z-r}^z\psi(j(x,r))\,dx\right]dr.
$$
三系数分别有绝对上界 $CK,C/R^2,C/(\delta R^2)$。若在 $z$ 所涉及的全部区间上 $\psi$ 都取同一个线性分支，则三个系数为零。尤其 $G_{2R}$ 外若
$\frac1R\int_{z-2R}^{z+2R}(u-\sigma)^2$ 足够小，则每个平均值与 $\sigma(z)$ 相差至多 $1/4$。因此系数支撑的长度至多为 $C(D+Rn)$。用 $1+u^2+f^2\le C(1+d+e)$ 即得
$$
               \int |Q_R f|+|W_R uf|\le \frac C{\delta R^2}(D+Rn).    \tag{4}
$$

把 $P_R(z)$ 中的每个 $j(x,r)$ 换成 $r m_R(z)$，所得记作 $P_R^0$。对 $r$ 分部积分，有
$$
 P_R^0=\int\chi_R(r)\big(\psi_R(rm_R)-rm_R\psi_R'(rm_R)\big)\,dr .
$$
记 $E_R=P_R-P_R^0$。由有界性及 $\psi_R$ 的一致 Lipschitz 界，
$$
  |P_R^0|+|E_R|\le CK,\qquad
       \sum_i\|E_{R_i}\|_2^2\le C(D+R_* n).                           \tag{5}
$$
确实令 $r=aR,\ x=z-br$，差的绝对值由 $|J_{R,a,b}-m_R|$ 关于 $1\le a\le2$ 和 $0\le b\le1$ 的平均控制，另加 $b=0,1$ 的两项。权重总质量有绝对上界。对这些平均用 Cauchy 不等式及 (3) 即可。

## 4　控制伸缩项

任给 $\epsilon>0$，下面安排所有参数使
$$
                         |\dot{\bar B}|\le \epsilon D+C_\epsilon n^{3/2}.  \tag{6}
$$
先对各尺度估计常数替换项 $P_R^0$。它在 $\delta\le |m_R|\le K/2$ 为零。在 $|m_R|<\delta$，其绝对值至多为 $C\delta$，而这个集合的长度至多为 $C(D+Rn)$，故该部分 $\int |P_R^0 v|\le C\delta (D+Rn)$。

取 $S_R=\{ |m_R|>K/2\}\setminus G_{4R}$。这里有
$$
                         \int_{S_R}(1+u^2)\le C K^{-4}D .              \tag{7}
$$
为证此式，取离 $S_R$ 不超过 $R$ 的中心 $y$。记 $U$ 为 $[y-2R,y+2R]$ 上 $u^2$ 的平均，$D_y$ 为 $[y-3R,y+3R]$ 上 $d+e$ 的平均。则 $U\ge K^2/8$，且大窗口内 $\sigma$ 恒定，$\sigma u\ge-1/2$。用支撑在大窗口内、在小窗口等于一的非负截断 $\zeta$，取值至多为一且 $|\zeta''|\le C/R^2$。由
$$
          \int\zeta\sigma u^3=\int(\zeta\sigma f-2\zeta''\sigma u),
          \qquad |u|^3\le \sigma u^3+1/4
$$
和 Hölder 不等式得到 $U^{3/2}\le C(1+\sqrt{D_y})$，其中 $R\ge1$，常数与尺度无关。故 $K$ 足够大时 $1+U\le C K^{-4} D_y$。将 $S_R$ 上的积分写成先在 $[y-R,y+R]$ 上对 $\mathbf1_{S_R}(1+u^2)$ 平均，再对 $y$ 积分，前者至多为 $2(1+U)$。由 $\int D_y\,dy=D$ 得 (7)。边界处可只取平均严格为正的中心，避免端点选择。

由于
$$
 |v|\le1+u^2+|u|\sqrt e ,
$$
(7) 给出 $\int_{S_R}|P_R^0 v|\le C D/K$。对 $G_{4R}$ 上的任意系数 $F$，只要 $|F|\le C K$，由 (2) 第一式和 Young 不等式，
$$
             \int_{G_{4R}}|Fv|\le \eta D+C_{\eta,R,K}n^{3/2}         \tag{8}
$$
对任意 $\eta>0$ 成立。

还需估计 $E_R v$。在 $G_{4R}$ 内仍用 (8)。在其外且 $|u|>M>2$ 的部分，由 (2) 第二式，
$$
           \int |E_R v|\le C K M^{-1/2}(D+n^{3/2}).
$$
事实上这部分 $\int(1+u^2)\le C(D+n^{3/2})/M$，另对 $|u|\sqrt e$ 用 Cauchy 不等式。在 $|u|\le M$ 时，$v^2\le C_M(d+e)$，故 (5) 给出
$$
   \frac1l\sum_i\int_{\{|u|\le M\}} |E_{R_i}v|
       \le \frac{C_M}{\sqrt l}\sqrt{D(D+R_* n)} .                     \tag{9}
$$
依次选 $\delta$ 小、$K$ 大、$R_0$ 大、$M$ 大、$l$ 大，最后在有限次 (8) 中取足够小的 $\eta$。与 $R_* n$ 相关的费用都允许并入 $C_\epsilon n^{3/2}$。结合 (4) 到 (9) 得 (6)。

## 5　闭合估计

取 $A=H-2\bar B$。由 $0\le B_R\le\int|u|$ 得下界。每一固定尺度都有 $H-2B_R\le C_R D$，这正是[零点等价定理第 1 节](Defect.zh.md)的好窗口论证。满窗口上 $\int(d+e)$ 小时，曲率同号且 $1/2<|u|<2$，角度读数与绝对转角一致。坏窗口的长度和所含的平均绝对曲率积分都由 $C_R D$ 控制。

[一次换向第 4 节](Passage.zh.md)给出 $\dot H+c_0D\le C n^{3/2}$。取 $\epsilon<c_0/4$，应用 (6) 及 $A\le C D$ 就得到 (1)。

**等号的约定。** 采用 $u>1/2,\ u<-1/2$ 的严格计数时，可在相邻异号组之间的闭间隔取切点。两个组的闭包不相交，切点处仍可取 $u=0$。需要在长间隔中取小导数点时用中值定理。分段后仍有 $\sigma u\ge-1/2$。一次换向证明在短弧上的收费可以直接以总组数为界，故不依赖样本端点是否达到。以上论证全部成立。

本篇没有给出任意流上 $n$ 的先验上界。它把[六次换向分界](Six.zh.md)所需的紧性归结到同一个半单位计数。 [八条 Lean 定理](Lean/Scales.lean)以 $V(t)=(1+t^2)^{-1}$ 将平方乘子控制为 $14(V(t)-V(2t))$，验证频率求和及若干标量步骤。
