# 长时间停留的精确首项

[定量延拓](Continuation.zh.md) · [相对应力下的指数尺度](Scale.zh.md) · [原有的两尾极限](TwoTails.zh.md) · [旋转闭合](Rotating.zh.md)

[先前的位移证明](Rotating.zh.md)先固定一个 $m$，再让停留时间趋于无穷。本篇需要同时控制这两个量。我们把鞍点附近的一步在两根坐标轴上的一次横向变化准确整理，再算长段两端。这样只需在同宿轨道上保留固定个数的时间段，不必等到两条尾端的误差小于未知的横截角。

## 1　以摆的一段时间为一步

沿用[定量延拓稿](Continuation.zh.md)的记号。固定 $0<t^0<1$，在 $|z|<c_2$ 上取
$$
       t=t^0+z/m,\qquad h=\sqrt{a_m(t^0)},\qquad k=\lfloor1/h\rfloor,
       \qquad b=\varepsilon^2\beta,\qquad F_\beta=D_\beta^k .
$$
$F_\beta$ 称为一步，包含 $k$ 个原来的慢半周。这里的 $z$ 始终用来标记鞍点，离开鞍点时作局部坐标。以下常数可依赖 $t^0$。用 $E_m$ 表示至多 $e^{Cm}$ 的正上界，允许每次使用时改变 $C$。对有界正数说其逆受 $E_m$ 控制，指有 $e^{-Cm}$ 的下界。

在[交点稿 (2)](Crossing.zh.md)的缩放坐标下，$F_0$ 在所用的有限段上趋于摆的时间一映射，包括固定阶导数。其反演在适当的局部坐标中为 $(u,v,z)\mapsto(v,u,z)$，入射前的不稳定轴是 $v=0$，出射后的稳定轴是 $u=0$。轴上 $z$ 精确保持。轴的选择可用[闭合稿第 2 节](Closing.zh.md)的相加公式，取鞍点处 $\partial_u x=1$。鞍点的较小横向乘数记为 $\lambda(z)$。令 $j^0=j(t^0)$，
$$
 \lambda(z)\longrightarrow
        \exp(-\exp(-\sigma z/2)),\qquad
        \sigma=\kappa P\,r_j(e_*,j^0) j'(t^0)>0 .
$$
这是交点稿 (3)、(4) 中摆的线性化，因为
$(j(t)-j^0)/\varepsilon=P j'(t^0)z+o(1)$。对 $c_2$ 取小的固定值，$m$ 充分大，可要求在小复域及实轴上分别有
$$
      0.33\le|\lambda|\le0.41,\qquad
                   \lambda>0,\quad \lambda_z/\lambda\ge c_3>0
                        \quad\text{（后两项在实轴）}.                 \tag{1}
$$

后面只用到 $|\beta|\le e^{-Cm}$ 内的全纯依赖，常数 $C$ 可足够大。为核对，在固定正轴比处取[闭合稿](Closing.zh.md)的局部平移图表。一次 $D_\beta$ 是正则慢段，求 $\beta$ 的固定阶导数在缩放后至多为 $E_m$，因为原图表的改动和正则段的解有固定复域界，$h^{-1}$、$\varepsilon^{-1}$ 都受 $E_m$ 控制。沿 $k$ 个小步，$D_0$ 的导数至多 $1+Ch$，$k h\le1$。选取 $\beta$ 的复半径，使 $k E_m|\beta|$ 远小于所用的邻域宽度，逐步求和即得 $F_\beta$ 在略小域全纯有界，固定阶 $\beta$ 导数至多 $E_m$。一次 $F_\beta$ 的转角提升 $\mathcal L^{(k)}_\beta$ 是这 $k$ 个半周转角之和，同域上有 $E_m$ 界。在鞍点处
$$
    \mathcal L^{(k)}_0(0,0,z)=k\,\ell(j(t)),\quad
      g(z):=\left.\partial_\beta (F_\beta)_z(0,0,z)\right|_0
           = \frac{km}{j'(t)}\,g_{\rm old}(j(t)).                    \tag{2}
$$
$g_{\rm old}$ 是闭合稿 (2) 的投影，模与 $\varepsilon^{3/2}$ 同阶。确实局部 $dz$ 就是左不变向量乘 $m/j'(t)$，在 $k$ 步上贡献相加。因此 $|g|$ 在实轴有 $E_m^{-1}$ 下界。

## 2　使两轴上的横向变化也成为常数

写 $U=u'$，$v$ 仍是本步的输入。实轴上取实坐标。我们可以在固定大小的小复邻域中达到以下准确形式，
$$
 \begin{split}
     u  &= \lambda(z)U+U^2 v\,p(U,v,z)+\beta B_1(U,v,z,\beta),\\
     v' &= \lambda(z)v+U v^2 q(U,v,z)+\beta B_2(U,v,z,\beta),\\
     z' &= z+U^2v^2 e(U,v,z)+\beta B_3(U,v,z,\beta).
 \end{split}                                                         \tag{3}
$$
$p,q,e$ 全纯一致有界，$B_i$ 全纯，固定阶导数至多 $E_m$，$B_3(0,0,z,0)=g(z)$。三次换元只针对 $\beta=0$，之后保持不动。以下说明具体作法。

**轴向。** 在不稳定轴对逆映射 $f(u)=\lambda u+O(u^2)$ 作一维线性化，使用 $\lim_{j\to\infty}\lambda^{-j} f^j(u)$。邻域可取至 $|f(u)|\le0.45|u|$，相邻项的差由 $C|u|^2(0.45^2/0.33)^j$ 控制，故一致全纯且在零点导数为一。稳定轴由反演作相同变换。此后在两轴上恰为乘 $\lambda$ 的收缩方向。用[两尾稿 (10)](TwoTails.zh.md)的记法，写
$$
               u=U a(U,v,z),\quad v'=v d(U,v,z),\quad
                            z'=z+Uv e_0(U,v,z).
$$
于是 $a(U,0,z)=d(0,v,z)=\lambda(z)$。

**横向。** 暂省略 $z$，令
$$
            Q(U)=\prod_{j\ge0}\frac{\lambda}{d(\lambda^j U,0)} .
$$
因 $d(U,0)=\lambda+O(U)$，乘积一致收敛，局部非零，$Q(0)=1$。同时换
$\tilde u=u Q(v,z),\ \tilde v=v Q(u,z)$。沿不稳定轴的新横向系数是
$Q(U)d(U,0)/Q(\lambda U)=\lambda$。反演给另一轴上的系数也为 $\lambda$。这个变换在轴上不改变参数，故 $a-\lambda,d-\lambda$ 都含因子 $Uv$。

**中性方向。** 仍将新坐标记作 $u,v,z$，把 $z'-z$ 写成 $Uv e_0(U,v,z)$。由逆向交换 $U,v$，$e_0(0,0,z)=0$。取
$$
       L(U,z)=-\frac1{\lambda(z)}\sum_{j\ge0} e_0(\lambda(z)^j U,0,z),
       \qquad \tilde z=z+uv[L(u,z)+L(v,z)] .
$$
新系数在 $v=0$ 处为
$e_0(U,0,z)+\lambda(L(U,z)-L(\lambda U,z))=0$。
在 $U=0$ 处由反演也为零。前两行的轴上系数不变，故第三行准确含 $U^2v^2$。换回小的 $\beta$ 后即得 (3)。没有主张整个三维映射被线性化。

## 3　两段有限往返

在 $H_\pm$ 的前后各取固定 $r$ 步 $F_0$，$r$ 充分大，使两端在 (3) 的小邻域内。记这两段及其延拓为 $G_\pm=F_\beta^{2r}$，端点为
$$
                (h_\pm(z),0,z),\qquad(0,h_\pm(z),z)
                               \quad(\beta=0).
$$
$h_\pm$ 是带符号的轴坐标，与步长 $h$ 有别。它们可一致小，且选定 $r$ 后模有固定正下界，由摆的两支收敛得到。记
$$
     D_H=\left.\partial_{u_L}u_R\right|_{(h_H,0,z),\,\beta=0},
                    \qquad H=+,- .
$$
下标 $L,R$ 表示左、右两端。$D_H$ 全纯一致有界，实轴上
$$
                     E_m^{-1}|d_H|\le |D_H|\le E_m |d_H| .            \tag{4}
$$
为证明，把输入的 $u_L$ 切向量送到交点，它是 $v_H$ 乘远离零的因子。把输出的 $du_R$ 拉回交点，它的核为稳定面，即由 $R_{0*}v_H,\ \partial_z H_H$ 张成的平面。缩放坐标中这两个向量张成的面积有正下界，因为交点在固定面上横截，摆极限时标记与纤维相互独立。固定 $r$ 步的导数及逆有界且不退化。因此在缩放坐标中该读数与对应行列式的模可比，变回 $(x,y,j),t$ 即得 (4)。

给定 $(v_L,u_R,z_L,\beta)$ 求 $(u_L,v_R,z_R)$。在 $D_H\ne0$ 的点有局部解图，所有一阶系数乘 $D_H$ 后都全纯、模至多 $E_m$，这是只解一条标量方程的隐函数公式。特别地以坐标轴为基准，
$$
        dz_R=dz_L+B_H(dv_L-du_R)+\gamma_H\,d\beta,\qquad
        B_H=h_H A_H^z .                                               \tag{5}
$$
前一式在 $\beta=0$ 的端值部分来自[两尾的传递](Rotating.zh.md)，$\gamma_H$ 是端值固定时的 $\beta$ 导数。后一式在这里是等号。由 (3)，沿入射轴的[传递递推 (12)](TwoTails.zh.md)中乘子为一，加项为零。沿每 $k$ 个半周取子列，$B_H/h_H$ 就是尾部极限。上述坐标在鞍点保持轴的线性尺度，$z=m(t-t^0)$，故
$$
                   A_-^z-A_+^z=m(A_--A_+).                          \tag{6}
$$
即使换元在 $uv$ 项上不同，两者之差也不受影响。

## 4　停留段的三条端值展开

记 $P_l$ 为在 (3) 附近停留 $l$ 步。给定 $v_0=b_0,u_l=a_0,z_0=z$，记输出为
$(u_0,v_l,z_l)$。本节 $a_0,b_0$ 只是两个小端值。取 $\lambda=\lambda(z)$。下式中的多项式 $\mathcal P$ 均指 $(1+l)$ 的固定次幂乘 $E_m$。在 $\beta=0$，
$$
 \begin{split}
       u_0&=\lambda^l a_0+O(\mathcal P|\lambda|^{2l}),\\
       v_l&=\lambda^l b_0+O(\mathcal P|\lambda|^{2l}),\\
       z_l&=z+O(\mathcal P|\lambda|^{2l}).
 \end{split}                                                         \tag{7}
$$
在同一点取端值固定的导数，有
$$
 \begin{split}
   \partial_\beta u_0&=U_s(b_0,z)+O(\mathcal P|\lambda|^l),\\
   \partial_\beta v_l&=V_u(a_0,z)+O(\mathcal P|\lambda|^l),\\
   \partial_\beta z_l&=l g(z)+Z_s(b_0,z)+Z_u(a_0,z)
                                           +O(\mathcal P|\lambda|^l).
 \end{split}                                                         \tag{8}
$$
四个函数在固定小复域有 $E_m$ 界，与 $l$ 无关。具体地，省略 $z,\beta=0$ 的自变量，
$$
 \begin{array}{ll}
  U_s(b_0)=\displaystyle\sum_{i\ge0}\lambda^i B_1(0,\lambda^i b_0),
   & V_u(a_0)=\displaystyle\sum_{i\ge0}\lambda^i B_2(\lambda^i a_0,0),\\
  Z_s(b_0)=\displaystyle\sum_{i\ge0}[B_3(0,\lambda^i b_0)-g],
   & Z_u(a_0)=\displaystyle\sum_{i\ge0}[B_3(\lambda^i a_0,0)-g].
 \end{array}                                                         \tag{9}
$$
最后，设 $\mathscr L_l$ 为停留段总转角，则在 $\beta=0$
$$
 \mathscr L_l=l k\,\ell(j(t))+I_s(b_0,z)+I_u(a_0,z)
                                 +O(\mathcal P|\lambda|^l).          \tag{10}
$$
这里 $I_s,I_u$ 是 $\mathcal L^{(k)}_0$ 在两轴上的增量减鞍点值后求和，稳定轴按 $\lambda^i b_0,\ i\ge0$，不稳定轴按 $\lambda^i a_0,\ i\ge1$。三式在小复域一致，固定阶端值及 $z$ 导数只增加多项式。以下给出证明。

**存在和导数。** 用[长停留估计](Closing.zh.md)的权重
$\rho^{l-i}+1/l,\rho^i+1/l$，取 $\rho\in(0.5,1)$，中性分量取常数权。前两行按 (3) 迭代，第三行从 $0$ 到 $i-1$ 求和。含 $\beta$ 项的系数及一阶导数至多 $E_m$，故只需 $|\beta|l E_m$ 充分小就得到同一保球压缩。在这里取 $E_m$ 足够大。其余项的收缩性直接由 $|\lambda|\le0.41$、小端值及
$\sum_{i=0}^{l-1}(\rho^{l-i-1}+1/l)(\rho^i+1/l)=O(1)$
得到，可先将横向球的半径取小，再限制 $|\beta|l E_m$。具体地，中性球半径也可与横向球半径取成同一小量，前两行对 $z$ 的变化由小横向量控制。故内部状态在 $|\beta|\le c/(l E_m)$ 上全纯有界。固定阶 $\beta$ 导数至多 $\mathcal P$，角度和也有相同类型的界。

**零参数轨道。** 减小端值邻域，先有
$|u_i|\le C\,0.45^{l-i},\ |v_i|\le C\,0.45^i$。
因此 $|z_i-z|\le C l\,0.45^{2l}$。前两行的每个乘子除以 $\lambda$ 后与一相差至多
$C(|z_i-z|+|u_{i+1}v_i|)$，总和趋于零。取乘积得到
$|u_i|\le C|\lambda|^{l-i},\ |v_i|\le C|\lambda|^i$。再做一次同样的估计，得到
$$
 \begin{split}
       u_i &= \lambda^{l-i}a_0(1+O(\mathcal P|\lambda|^l)),\\
       v_i &= \lambda^i b_0(1+O(\mathcal P|\lambda|^l)),\qquad
       z_i=z+O(\mathcal P|\lambda|^{2l}).
 \end{split}                                                         \tag{11}
$$
端值为零时直接用恒零轴，故 (7) 成立。把角增量在两轴上分别求值后减去重复的鞍点值，余项带 $u_i v_i$ 或 $z_i-z$。用 (11) 求和并补无穷尾就得 (10)。

**一次变分。** 在 (3) 的第一行求 $\beta$ 导数，移出常系数 $\lambda\,\partial_\beta u_{i+1}$。把该行乘 $\lambda^i$ 从 $0$ 到 $l-1$ 求和。端值导数为零，故左端为 $\partial_\beta u_0$。含 $\lambda(z_i)-\lambda$ 的项由 (11) 直接控制。微分 $\lambda(z_i)$ 带因子 $u_{i+1}$，微分 $U^2v p$ 也至少保留一个 $u_{i+1}$，故乘权后的各项均为 $O(\mathcal P|\lambda|^l)$。在 $B_1$ 中把 $u_{i+1}$ 换成零、$v_i$ 换成 $\lambda^i b_0$，同样由 (11) 控制。补上尾和，得到 (8) 第一式。第二式用权 $\lambda^{l-1-i}$，对应保留一个 $v_i$。最后一行微分后至少保留 $u_{i+1}v_i$。在 $B_3$ 中分出两轴和鞍点常数，混合余项也带这两个因子。按 (11) 求和就得 (8) 第三式。所有余项均可先除以相应的 $\lambda^l$ 或 $\lambda^{2l}$ 再对端值及 $z$ 用 Cauchy 估计，因此保留的是同一点的 $|\lambda(z)|$，没有把它换成全区间最大值。

## 5　中性速度的有限修正

为下一篇记录一对往返所需的量，
$$
 \begin{split}
       C_H&=\gamma_H+B_H(V_u(h_H)-U_s(h_H))
                            +Z_s(h_H)+Z_u(h_H),\\
       R_s&=(s+1)n g+C_++C_-,\qquad s\in\{3,4\},\\
       C_*&=h_+ h_-\,m(A_--A_+).
 \end{split}                                                         \tag{12}
$$
$n$ 为正整数，后文取 $n=\lceil e^{Dm}\rceil$。两个停留段长度分别为 $n,sn$。每次往返左边的 $v_L$ 从前段带入 $V_u(h_H)$，右边的 $u_R$ 从后段带入 $U_s(h_H)$，故 (5) 及 (8) 给出上述常数。改变其中的一个长度时，只有按步数相加的 $g$ 随之改变，误差见下一篇。

**选取引理。** 有常数 $C_4$，对任意固定的 $D>0$ 和充分大的偶数 $m$，可同时选择 $s=3$ 或 $4$ 以及实标记区间 $J$，长度 $\ge e^{-C_4m}$，使在 $J$ 上
$$
  |\partial_z\log|f||\le e^{C_4m},\qquad
       e^{-\exp(C_4m)}\le |f|\le e^{\exp(C_4m)}
     \quad(f=D_+,D_-,C_*,R_s).                                      \tag{13}
$$
区间在 $|z|<c_2/4$ 内。$D$ 只影响 $m$ 的下限。

**证明。** 在[定量延拓 (4)](Continuation.zh.md)的点，$D_\pm$ 由 (4) 有同类下界，且 $R_4-R_3=n g$，故至少一个 $R_s$ 的模不小于 $n|g|/2$。固定这一个 $s$。将
$$
                         D_+,\quad D_-,\quad D_+D_-R_s
$$
作为该稿 (5) 的附加因子。最后一个全纯，由 (5) 的隐函数公式，每个 $C_H$ 乘 $D_H$ 就在整盘全纯，界为 $E_m$。全部因子上界至多 $e^{(C+D+1)m}$。应用该稿 (5)，利用 (1) 中 $Q$ 的定义（见定量延拓稿）及 $h_\pm$ 的正模下界，就得到 (13)。从 $t$ 换到 $z$ 仅花固定次幂。

在 $J$ 上的每点附近，往返段端值解图还可取大小至少 $e^{-\exp(C_5m)}$ 的复邻域，至所需固定阶的导数不超过 $e^{\exp(C_5m)}$。这是由于 $G_\pm$ 本身在 $|\beta|\le e^{-Cm}$ 及固定小轴坐标域上的固定阶导数至多 $E_m$，所解的一个标量主元有 (13) 下界。用该点导数作线性逆，在半径为下界平方乘 $E_m^{-1}$ 的小球上收缩即可，常数 $C_5$ 允许增大。以下仅在这些小域中作隐函数运算。实参数可以沿整个 $J$ 变化。

[按两种停留长度闭合并计数](Scale.zh.md)
