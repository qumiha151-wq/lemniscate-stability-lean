# 自由弹性流中带对数因子的长度增长

**研究稿。** 本文针对 [Miura–Wheeler 第 1.2 节](https://arxiv.org/pdf/2404.12619v3#page=4) 中的长度问题构造一个例子。[存在性定理](../../LengthGrowth/ActualFlow/SmoothOutcome.lean)已在 Lean 中核验。所得曲线在时空上联合光滑，逐点满足原方程，速度没有切向分量。

**定理。** 存在一条转数为零的光滑闭浸入平面曲线，其自由弹性流对所有物理时间 $t\ge0$ 存在，且对某个 $\omega>0$，
$$
 \lim_{t\to\infty}\frac{\operatorname{Length}(\gamma(t))}
 {t^{1/4}\log t}=2\cdot2^{1/4}\omega .
$$
这里 $\omega$ 是剖面参数，与转数不同。允许自交。这个例子给出 $L(t)/t^{1/4}\to+\infty$，因而肯定回答了原文的存在性问题。

## 1. 已核验的起点

用 $\tau$ 表示归一化时间，用 $s$ 表示归一化弧长。先在四分之一弧上工作。对曲率 $k$ 定义
$$
 F[k]=k_{ss}+k^3/2,\qquad
 G[k](s)=-k(s) k_s(s)+\int_0^s(k_s^2+(1-k^4)/2)\,dr ,
$$
于是 $G_s=1/2-kF$。归一化曲率算子为
$$
 B(k)=-F_{ss}-k^2F+G k_s+k/2 .
$$
[read_core](../../LengthGrowth/ActualFlow/ReadCoreMain.lean) 从实际构造的剖面出发。以下概述使用的结论，详细定义以所链接的定理为准。

* 有光滑剖面 $K$，满足 $B(K)=0$、$K(0)=K''(0)=0$，$0<\omega<1/8$。[剖面衰减](../../LengthGrowth/ActualFlow/ShortDecay.lean) 给出 $|K-1|+|G[K]+\omega|+\sum_{i=1}^{5}|K^{(i)}|\le C e^{-s/8}$，$s\ge0$。剖面存在性沿用了有限证书。本稿的极限过程不需要随初始长度增加的数值计算。
* 固定一个可取任意小的许可权重 $0<\eta<\omega/256$。对所有充分大的 $R$ 令 $L=R+\omega\tau$，$K_\ell(s)=1+\chi(4s/\ell)(K(s)-1)$，其中 $\chi$ 光滑，$\chi(4s/\ell)=1$ 于 $s\le\ell/8$，靠近右端为零。
* 在加权后外力空间的球 $\|g\|\le 1/R$ 上，[响应族](WeakResponse.md) 给出扰动 $u_g(\tau,x)$，$0<x<L$，以及[长度修正](ResponseLength.md) $b_g$。实际四分之一长度为 $\ell=L+b_g$，$b_g(0)=0$，$|b_g|\le1/2$。写 $m=\ell/L$，$s=mx$，$V(s)=u_g(\tau,s/m)$。此时
$$
 k=K_\ell+V,\qquad G_g=G[k](\ell),\qquad
 \ell'=-G_g,\qquad \ell(\tau)-\omega\tau\ \text{有有限极限}.
$$
* 位置投影在初始时刻精确为零，即 $\int_0^R\cos(\int_s^R k(0,r)\,dr)\,ds=0$。混合边界条件为左端函数值及二阶导数为零，右端一阶及三阶导数为零。高阶边界条件按几乎处处时间的内侧迹理解。它们同时适用于 $K_\ell$ 和相应坐标下的扰动。

以下各 $C$ 可不同，只依赖固定的剖面、权重、截断函数与求解器常数。对球内两输入 $g,j$ 记 $d=\|g-j\|$，用 $\Delta$ 表示在同一个参考点 $x$ 比较两个结果。由 [ReadMain](../../LengthGrowth/ActualFlow/ReadMain.lean)、[ReadSpeed](../../LengthGrowth/ActualFlow/ReadSpeed.lean) 和 [ReadBell](../../LengthGrowth/ActualFlow/ReadBell.lean)，对于几乎每个 $\tau$，
$$
 |G_g|\le C,\quad |\Delta b|+|\Delta G|\le C\sqrt R\,d,\qquad
 X(u_g)\le C R^{-1}e^{-\eta\tau},\quad X(u_g-u_j)\le C d e^{-\eta\tau},
$$
其中
$$
 X(v)=\|v\|_\infty+\|v_x\|_\infty+\|v\|_2+\|v_x\|_2+\|v_{xx}\|_2
$$
在 $[0,L]$ 上计算。这些界的常数在 $R$ 充分大时统一。二阶导数使用 [ReadUpper](../../LengthGrowth/ActualFlow/ReadUpper.lean) 识别的代表。

## 2. 只须控制三个余项

写 $U=k-K$，$N_K(U)=B(K+U)-B(K)-B'[K]U$，并定义
$$
 \rho(\ell,s)=-\frac{4s}{\ell^2}\chi'(4s/\ell),\qquad
 \mathcal R_g(x)=B'[K](K_\ell-K)(s)+N_K(U)(s)
       +G_g\,\rho(\ell,s)(K(s)-1).
$$
该 $\rho$ 等于固定 $s$ 时截断函数对 $\ell$ 的偏导。$\mathcal R_g$ 即 [ReadCore.rest](../../LengthGrowth/ActualFlow/ReadCore.lean)。由[伸缩项和输运项的估计](MovingTerms.md)，它们已分别占用收缩预算的八分之一。

[ReadTestCore.slice_test](../../LengthGrowth/ActualFlow/ReadTestCore.lean) 把余下任务归结为证明存在一个统一的 $C$，使
$$
 \begin{aligned}
 \|\mathcal R_0\|_2&\le C R^{-2}(1+\sqrt L)e^{-2\eta\tau},\\
 \|\mathcal R_g-\mathcal R_j\|_2&\le C R^{-1}d(1+\sqrt L)e^{-2\eta\tau}.
 \end{aligned}\tag{1}
$$
下标 $0$ 指零外力输入。其曲率扰动因位置校正而可能非零。下面第一条实际对球内所有输入成立。

## 3. 逐时估计的解析证明

### 3.1 固定截断区域

对参数 $b$ 令 $D_b=m^{-1}\partial_x$，$\kappa=K(mx)$，$p=K'(mx)$，$q=K''(mx)$。将截断差拉回参考坐标得到
$$
 f_b(x)=(K_\ell-K)(mx)=(\chi(4x/L)-1)(K(mx)-1).
$$
这是证明中消除移动截断困难的一步。$\chi$ 的自变量完全不含 $b$。记 $c_L=\chi(4x/L)-1$，$h=K-1$。对 $0\le i\le4$，
$$
 D_b^i f_b=\sum_{a=0}^i {i\choose a}m^{-a}
    c_L^{(a)}(x) h^{(i-a)}(mx).
$$
对 $b$ 求偏导只需把 $m^{-a}$ 换为 $-a m^{-a-1}/L$，或把最后的 $h^{(i-a)}$ 换为 $(x/L)h^{(i-a+1)}$，两份相加。各项均支撑在 $x\ge L/8$，那里 $mx\ge (L-1/2)/8$，$|c_L^{(a)}|\le C L^{-a}$。所以
$$
 |D_b^i f_b|+|\partial_b(D_b^i f_b)|\le C e^{-L/64}. \tag{2}
$$
常数吸收 $e^{1/128}$。同理，$\kappa,p,q,G[K](mx)$ 及其 $b$ 偏导一致有界。对 $G$ 用 $G_s=1/2-KF[K]$。另有 $\|p\|_2+\|\partial_b p\|_2\le C$，这是由 $m\ge1/2$ 和空间指数衰减直接积分得到的。

线性化中唯一的原函数项是 $p\,\mathcal V_b(f)$，其中
$$
 \mathcal V_b(f)(x)=-\kappa D_b f+p f
       -2m\int_0^x(q+\kappa^3)f\,dy .
$$
其余各项是 $D_b^4 f,D_b^2 f,D_b f,f$ 乘有界系数，见[线性化公式](../../LengthGrowth/ActualFlow/ShortLinearized.lean)。由 (2)，原函数及其 $b$ 偏导有 $Cx e^{-L/64}$ 界，包括换元系数 $m$ 的导数。外面的 $p$ 及其 $b$ 偏导至多为 $C e^{-x/16}$。由于 $xe^{-x/16}\le16$，第一个余项及其 $b$ 偏导[逐点均不超过](../../LengthGrowth/ActualFlow/BellLinear.lean) $C e^{-L/64}$。最后一个余项利用
$$
 \rho(L+b,mx)=m^{-1}\rho(L,x)
$$
及同一支撑条件。对这个项只对 $\rho(\ell,mx)(K(mx)-1)$ 求 $b$ 偏导，$G_g$ 的差使用第 1 节的速度差界。

合并首尾两项，空间 $L^2$ 范数至多 $C\sqrt L e^{-L/64}$，差值至多再乘 $\sqrt R\,d$ 和一个固定常数。由于 $2\eta/\omega<1/128$，
$$
 e^{-L/64}\le e^{-L/128}e^{-2\eta\tau}.
$$
又有 $1\le R\le L$，故 $e^{-L/128}\le128^2/R^2$。[这两项](../../LengthGrowth/ActualFlow/BellBudget.lean) 各自满足 (1)。

### 3.2 非线性余项

设 $W=f_b+u_g$，$V_1=D_bW$，$V_2=D_b^2W$。设 $Y_g$ 为三者的 $L^2$ 范数与前两者的 $L^\infty$ 范数之和。令 $Y=Y_g+Y_j$，令 $Z$ 为对应各分量之差的五个范数之和。第 1 节的界和 (2) 给出
$$
 Y\le C R^{-1}e^{-\eta\tau},\qquad Z\le C d e^{-\eta\tau}. \tag{3}
$$
具体地，对 $i=1,2$ 有 $|\Delta(m^{-i})|\le C|\Delta b|/L$。因此仅由伸缩系数变化带来的代价至多是 $C|\Delta b|R^{-1}L^{-1}e^{-\eta\tau}$，尾部另有 $C\sqrt L e^{-L/64}|\Delta b|$。这说明 (3) 对二阶弱导数同样成立。取 $R$ 充分大使 $Y\le1$。

写出[代数展开](../../LengthGrowth/ActualFlow/ScaleAlgebra.lean)在参考坐标中的形式
$$
 N_K(U)(mx)=P+\mathcal V_b(W)V_1+\mathcal H_b(W)(p+V_1),
$$
其中
$$
 \begin{aligned}
 P={}&-\tfrac52[W^2q+W(2\kappa+W)V_2]
       -3[2pWV_1+(\kappa+W)V_1^2]\\
     &-\tfrac12 W^2(10\kappa^3+10\kappa^2W+5\kappa W^2+W^3),\\
 \mathcal H_b(W)={}&-WV_1+
 m\int_0^x(V_1^2-3\kappa^2W^2-2\kappa W^3-W^4/2)\,dy .
 \end{aligned}
$$
这些公式使用 $U(0)=0$。在 $\mathcal V$ 的推导中对 $2\int K'U'$ 积分分部，原点项因该条件消失。

1. $P$ 的每个单项式至少含两个扰动因子，且至多含一个 $V_2$。将 $V_2$ 放在 $L^2$，其余因子放在 $L^\infty$。没有 $V_2$ 时任选一个扰动因子放在 $L^2$。逐因子作差，若差落在 $V_2$ 以外的扰动因子上且乘积含 $V_2$，仍把 $V_2$ 放在 $L^2$。因此
$$
 \|P\|_2\le CY^2,\qquad
 \|\Delta P\|_2\le C(YZ+|\Delta b|Y^2).
$$
2. 由 $\int_0^x |W|\le\sqrt L\|W\|_2$，
$$
 \|\mathcal V_b(W)\|_\infty\le C(1+\sqrt L)Y,\qquad
 \|\Delta\mathcal V\|_\infty\le C(1+\sqrt L)(Z+|\Delta b|Y).
$$
乘以 $V_1$ 时使用其 $L^2$ 界。
3. $\mathcal H$ 的积分中每个单项式至少有两个扰动因子。两项用柯西不等式，其余取上确界。差落在扰动因子上时，把该差和另一个扰动放在 $L^2$。积分外的乘积直接用上确界。于是
$$
 \|\mathcal H\|_\infty\le CY^2,\qquad
 \|\Delta\mathcal H\|_\infty\le C(YZ+|\Delta b|Y^2).
$$
这一项乘 $p+V_1$ 后，从一致范数转至 $L^2$ 只花费一份 $\sqrt L$。

综上，若 $\mathcal N_g(x)=N_K(U)(mx)$，则
$$
 \|\mathcal N_g\|_2\le C(1+\sqrt L)Y^2,\qquad
 \|\Delta\mathcal N\|_2\le C(1+\sqrt L)(YZ+|\Delta b|Y^2).
$$
代入 (3) 和 $|\Delta b|\le C\sqrt R\,d$ 即得 (1)。[逐时估计](../../LengthGrowth/ActualFlow/BellRest.lean) 对几乎每个时间切片成立。

### 3.3 闭球上的不动点

乘 $e^{\eta\tau}$ 再取时空 $L^2$ 范数。[ReadEnvelope](../../LengthGrowth/ActualFlow/ReadEnvelope.lean) 的核心是 $\int_0^\infty(1+\sqrt L)^2 e^{-2\eta\tau}d\tau\le C R$。由此
$$
 \|\mathcal R_0\|_\eta\le C R^{-3/2},\qquad
 \|\mathcal R_g-\mathcal R_j\|_\eta\le C R^{-1/2}d .
$$
所以 $R$ 足够大时，前者至多 $1/(4R)$，后者至多 $d/4$。另两项各占八分之一。把完整右端乘权重，在移动区间外置零，得到一个自映射，零输入范数至多 $1/(2R)$，Lipschitz 常数至多 $1/2$。[球内唯一不动点](../../LengthGrowth/ActualFlow/BellOutcome.lean) 给出所需弱解。这里的唯一性仅限于该外力球。

## 4. 从移动区间转到固定区间

以下只用不动点对应的 $u,b,\ell$。在任意有限时间窗 $(0,T)$ 上，$u$ 及其前四阶空间弱导数都在移动区域的 $L^2$ 中，见 [ReadEnergy](../../LengthGrowth/ActualFlow/ReadEnergy.lean)。[ReadSlice](../../LengthGrowth/ActualFlow/ReadWeak.lean) 的一、二阶代表在空间连续，故在开区间内部对一阶代表积分再取端点极限，导数关系延至闭区间的积分关系。三阶代表绝对连续。因此几乎每个切片属于 $H^4$。时间分量 $q_u$ 是弱导数，见 [ReadTime](../../LengthGrowth/ActualFlow/ReadTime.lean)。其局部时空 $L^2$ 性来自[加权解的时间分量和两个连续校正项](../../LengthGrowth/ActualFlow/ReadDot.lean)。单独的逐时 $L^2$ 性不能替代这一点。

令 $z=x/L=s/\ell$，$0<z<1$，$w(\tau,z)=K_\ell(\ell z)+u(\tau,Lz)$。给定任意光滑紧支测试函数 $\phi(\tau,z)$，用 $\phi(\tau,x/L)/L$ 的零延拓作为原弱式测试函数。其时间导数为
$$
 L^{-1}\phi_\tau-\omega L^{-2}(\phi+z\phi_z).
$$
[换元](../../LengthGrowth/ActualFlow/PassWeak.lean)后对 $z$ 积分分部，得到
$$
 \partial_\tau[u(\tau,Lz)]=q_u(\tau,Lz)+\omega z\,u_x(\tau,Lz).
$$
在归一化弧长坐标下写 $k(\tau,s)=w(\tau,s/\ell)$。原弱方程连同第 2 节的三个余项和[另外两项](MovingTerms.md)给出
$$
 q_u=B(k)(s)+G_g\rho(\ell,s)(K(s)-1)
           +(-G_g/m-\omega)z\,u_x .
$$
这里的 $B(k)$ 全部按 $s$ 求导。此等式在区间内部几乎处处成立。具体而言，$k^{(i)}=K_\ell^{(i)}+m^{-i}J_i(\tau,x)$，$J_i$ 是 $u$ 的空间导数代表。展开 $G$ 只需一次分部积分。将这些导数代表代入 $B$，用 $B(K)=0$、$U(0)=0$ 和第 3 节的多项式恒等式即得。[第四阶的运算](../../LengthGrowth/ActualFlow/PassSource.lean)仅是线性组合，无需对弱解假设全实轴 $C^4$。

$K_\ell(\ell z)$ 的时间导数包含 $\ell'\rho(\ell,s)(K(s)-1)$，与上式的 $G_g$ 项抵消。因此[固定区间方程](../../LengthGrowth/ActualFlow/PassSystem.lean)为
$$
 w_\tau=-F_{ss}-w^2F+A k_s+w/2,\quad
 A=G[k](\ell z)+z\ell',\qquad
 F=\ell^{-2}w_{zz}+w^3/2. \tag{4}
$$
这里 $F_{ss}=\ell^{-2}F_{zz}$、$k_s=w_z/\ell$。每个有限时间窗上 $\ell$ 有正下界和有限上界，$\ell'$ 有界，故 $w\in L^2(0,T;H^4)$，$w_\tau\in L^2(0,T;L^2)$。[内侧迹](../../LengthGrowth/ActualFlow/PassTrace.lean)给出
$$
 w(0)=w_{zz}(0)=w_z(1)=w_{zzz}(1)=0,\qquad A(0)=A(1)=0
$$
其中括号中为 $z$。这些断言只用四分之一弧内部的代表及其迹。

## 5. 在四分之一弧上直接证明光滑性

### 5.1 不延拓弱解

令 $w=w(\tau,z)$，$p=w_z$，下标 $z$ 总指固定区间的导数。取
$$
 \xi_i=(i+1/2)\pi,\quad e_i(z)=\sin(\xi_i z),\quad
 c_i=\int_0^1 w e_i,\qquad i=0,1,\ldots .
$$
[四次分部积分](../../LengthGrowth/ActualFlow/ModeGreen.lean)给出 $\int_0^1 w_{zzzz} e_i=\xi_i^4c_i$。每次分部时，一端由曲率迹消掉，另一端由 $e_i$ 的对应导数消掉。对 $w_z,w_{zzz}$ 用余弦投影，系数分别为 $\xi_i c_i,-\xi_i^3 c_i$。对 $w_{zz}$ 用正弦投影，系数为 $-\xi_i^2 c_i$。

虽然 $e_i(1)$ 不为零，时间弱式仍可用它检验。将 $e_i$ 乘以在两个端点附近为零、在内部趋于一的光滑截断。弱式中没有空间测试函数的导数，故两次控制收敛即可去掉截断。[时间投影](../../LengthGrowth/ActualFlow/ModeLimit.lean)和[一维弱导数引理](../../LengthGrowth/ActualFlow/ModePrimitive.lean)证明每个 $c_i$ 在紧正时间区间上绝对连续。

对几乎处处的时间，把方程中的二阶非线性项写成一阶散度。记
$$
 \begin{aligned}
 g&=w^2p,\qquad
 j=2\ell^{-2}wp^2-w^5/2+w/2+\ell^{-1}A p,\\
 w_\tau+\ell^{-4} w_{zzzz}&=-\tfrac52\ell^{-2}g_z+j.
 \end{aligned}
$$
此处 $A=G[k](\ell z)+z\ell'$ 只含 $w,p,\ell$ 和积分，见[固定区间算子](../../LengthGrowth/ActualFlow/PassOperator.lean)。$g(0)=g(1)=0$。于是[系数方程](../../LengthGrowth/ActualFlow/ModeOde.lean)成为
$$
 c_i'+\ell^{-4}\xi_i^4c_i=f_i,\qquad
 f_i=\tfrac52\ell^{-2}\xi_i\int_0^1 g\cos(\xi_i z)\,dz+\int_0^1 j e_i\,dz .\tag{5}
$$
[降阶公式](../../LengthGrowth/ActualFlow/ModeFlux.lean)中不再出现未知的二阶导数。$w,p$ 已联合连续，故 $g,j$ 在有限时间窗上也联合连续。

### 5.2 投影是否丢失了信息

若连续函数 $v$ 的全部正弦投影为零，由 $2\sin x\cos y=\sin(x+y)+\sin(x-y)$ 归纳可知，$v e_0$ 与 $\cos(\pi z)$ 的[一切多项式](../../LengthGrowth/ActualFlow/ModePowers.lean)正交。因 $\cos(\pi z)$ 将 $[0,1]$ 同胚映到 $[-1,1]$，由[多项式一致逼近](../../LengthGrowth/ActualFlow/ModeDense.lean)即得 $\int_0^1(v e_0)^2=0$。故 $v$ 在 $(0,1]$ 恒为零，连续性补上零点。这样只要证明级数一致收敛，就能[确定其和](../../LengthGrowth/ActualFlow/ModeUnique.lean)。

还有一条独立核验的估计。[二阶加权尾项](../../LengthGrowth/ActualFlow/ModeTrace.lean)在任意紧正时间区间上一致趋零。[曲率与一阶导数](../../LengthGrowth/ActualFlow/ModeRecovery.lean)分别等于正弦级数 $2\sum c_i e_i$ 和它的逐项导数，包括两个端点。

### 5.3 同一条估计逐阶提高正则性

固定 $0<s<a<T$，令 $\alpha=\min_{[s,T]}\ell^{-4}>0$。对 $N=2^n$，把 $N\le\xi_i<2N$ 的指标放在一组 $I_N$，其大小至多为 $N$。设
$$
 E_N=\sum_{i\in I_N} c_i^2,\qquad F_N=\sum_{i\in I_N} f_i^2.
$$
若 $F_N\le C N^{4-2r}$，由 (5) 乘 $2c_i$、求和并配方，
$$
 E_N'+\alpha N^4 E_N\le F_N/(\alpha N^4).
$$
[积分因子](../../LengthGrowth/ActualFlow/ModeBlock.lean)给出，对 $a\le\tau\le T$，
$$
 E_N(\tau)\le e^{-\alpha N^4(a-s)}E_N(s)
                  +\frac{C}{\alpha^2}N^{-4-2r} .
$$
由[贝塞尔不等式](../../LengthGrowth/ActualFlow/ModeBessel.lean)，$E_N(s)\le\|w(s)\|_2^2/2$，指数项快于任何幂次衰减。因此
$$
 \sum_{i\in I_N}\xi_i^{r+1}|c_i|
 \le \sqrt N(2N)^{r+1}\sqrt{E_N}\le C' N^{-1/2} .\tag{6}
$$
对 $N=2^n$ 求和收敛。[通用增阶定理](../../LengthGrowth/ActualFlow/ModeGain.lean)给出一致可和的界。于是正弦级数至 $r+1$ 阶可逐项微分，导数对时间与空间联合连续。偶阶导数在左端为零，奇阶导数在右端为零。

**起步。** 取 $r=1$。式 (5) 右边两组投影分别用余弦和正弦的贝塞尔不等式，得
$$
 F_N\le N^2\big(25\|g\|_2^2+\|j\|_2^2\big)\le C N^2.
$$
[这条界](../../LengthGrowth/ActualFlow/ModeFluxBound.lean)和[二阶导数的联合连续性](../../LengthGrowth/ActualFlow/ModeSecond.lean)已在 Lean 中核验。由内点导数的唯一性，新代表与原先的弱二阶导数几乎处处相同。

**归纳。** 假设正时间已有 $r$ 阶联合连续的空间导数，且上述端点消失规律成立。只需在端点按有限阶导数讨论奇偶性。$w$ 在左端奇、右端偶，$p$ 相反。由
$$
 A=-\ell^{-1}wp+\int_0^z(H-\overline H)\,dy,\qquad
 H=\ell^{-1}p^2+\ell(1-w^4)/2,\qquad \overline H=\int_0^1H\,dy ,
$$
$A$ 在两端均奇，因原函数在两端都为零，其导数均按偶性匹配。故 $g,j$ 有 $r-1$ 阶连续空间导数，$g$ 与 $p$ 同奇偶，$j$ 与 $w$ 同奇偶。[各投影分部积分](../../LengthGrowth/ActualFlow/StripProject.lean) $r-1$ 次，端点项逐次消失。对最后的导数用贝塞尔不等式，得 $F_N\le C N^{4-2r}$，[此界](../../LengthGrowth/ActualFlow/StripForcing.lean)与 (6) 合用即可[反复增阶](../../LengthGrowth/ActualFlow/StripAll.lean)。每次可把起始时刻取在目标时间窗之前。

**恢复时间导数。** 把[连续右端](../../LengthGrowth/ActualFlow/StripRhs.lean)对时间积分，由每个投影的绝对连续性和第 5.2 节的唯一性，得到 $w(\tau,z)-w(s,z)=\int_s^\tau \mathrm{RHS}(r,z)\,dr$。由此恢复[逐点时间导数](../../LengthGrowth/ActualFlow/StripTime.lean)。接着对时间积分式求空间导数，[微分与积分交换](../../LengthGrowth/ActualFlow/ArcSwap.lean)给出[各阶空间导数的时间方程](../../LengthGrowth/ActualFlow/TimeJet.lean)。假设 $\ell$ 与所有空间导数已有 $m$ 阶时间正则性，右端由乘积、正数的倒数、空间微分与空间积分组成，也有 $m$ 阶时间正则性。由两条时间方程即升至 $m+1$ 阶，见[混合导数归纳](../../LengthGrowth/ActualFlow/TimeMixed.lean)。

## 6. 用一段弧保持整条曲线闭合

仍在 $[0,1]$ 上工作。用 $s$ 表示归一化弧长，$\partial_s=\ell^{-1}\partial_z$。取逆时针法向，令
$$
 \theta=\ell\int_1^z w(\tau,y)\,dy,\quad
 T=(\cos\theta,\sin\theta),\quad N=(-\sin\theta,\cos\theta),\quad
 X=\ell\int_0^z T(\tau,y)\,dy .
$$
设 $q(\tau)=X_1(\tau,1)$。[初始位置条件](../../LengthGrowth/ActualFlow/PassPosition.lean)即 $q(0)=0$。由于 $w,\ell$ 连续，[这些原函数](../../LengthGrowth/ActualFlow/ArcPrimitives.lean)在初始时刻连续。

只需两次应用[同一个积分恒等式](../../LengthGrowth/ActualFlow/ArcBalance.lean)。若 $u_\tau=v_z$ 且 $v(\tau,x)=0$，则
$$
 \partial_\tau\int_x^z u(\tau,y)\,dy=v(\tau,z).
$$
这里时间导数在正时间窗上连续，空间导数在端点单侧取值。[积分求导](../../LengthGrowth/ActualFlow/ArcParam.lean)允许积分上下限反向。

第一遍取 $u=\ell w$，$x=1$。由 $G_s=1/2-wF$ 得 $A_z=\ell(1/2-wF)+\ell'$，代入 (4) 得
$$
 \partial_z(-F_s+wA)=\ell'w+\ell w_\tau .
$$
因 $F_s(1)=A(1)=0$，故 $\theta_\tau=-F_s+wA$。这里的[速度恒等式](../../LengthGrowth/ActualFlow/ArcVel.lean)用的是第 5 节已识别的空间导数。

第二遍取 $u=\ell T$，$x=0$。由 $T_z=\ell wN$、$N_z=-\ell wT$ 得
$$
 \partial_z(-FN+AT-X/2)=\ell'T+\ell\theta_\tau N .
$$
右端是 $\partial_\tau(\ell T)$。在 $0$ 处 $F=A=0$，故 $X_\tau=-FN+AT-X/2$。在 $1$ 处 $\theta=A=0$，取第一坐标便得到
$$
 q'=-q/2,\qquad e^{\tau/2}q(\tau)=q(0)=0 .\tag{7}
$$
[闭合条件的保持](../../LengthGrowth/ActualFlow/ArcClose.lean)只用到初始连续性。

最后反射。$w,F,X_2$ 在左端奇、右端偶，$\theta$ 左偶右奇，$A,X_1$ 在两端均奇，式 (7) 正是 $X_1$ 在右端所需的条件。由[反射拼接](../../LengthGrowth/ActualFlow/ArcMirrorSmooth.lean)与[两端同奇偶的情形](../../LengthGrowth/ActualFlow/ArcFold.lean)，$X$ 是 $4$ 周期的[光滑浸入](../../LengthGrowth/ActualFlow/LoopSpace.lean)，$|X_z|=\ell$。实值角 $\theta$ 本身也有周期 $4$，故转数为零。[速度方程](../../LengthGrowth/ActualFlow/LoopTime.lean)在接缝处仍成立。

分段核对时，只要两个符号。把 $z$ 写成 $2k+y$，$0\le y<2$。若 $y\le1$，令 $r=y,d=1$，否则令 $r=2-y,d=-1$。记 $\sigma=(-1)^k$。以 $r$ 处的值为右端，则
$$
 (X_1,X_2,\theta,w,F,A)(z)
 =(dX_1,\sigma X_2,\sigma d\theta,\sigma w,\sigma F,dA)(r).
$$
例如 $\sin\theta$ 取得因子 $\sigma d$，$\cos\theta$ 不变。这就解释了两坐标的速度公式为何与[同一组符号](../../LengthGrowth/ActualFlow/LoopCell.lean)相容。

## 7. 物理时间和实际周长

取 $\tau_0=1$、$\delta=e^{2\tau_0}$，令
$$
 \tau=\tfrac12\log(\delta+2t),\qquad
 a=e^{\tau/2},\qquad P(t,z)=a X(\tau,z).
$$
由 $d\tau/dt=a^{-4}$ 得
$$
 P_t=a^{-3}(-FN+AT),\quad v=|P_z|=a\ell,\quad \kappa=w/a.
$$
伸缩项抵消了 $-X/2$。由于物理弧长微分为 $v^{-1}\partial_z$，由[换元公式](../../LengthGrowth/ActualFlow/LoopPhysical.lean)得
$$
 P_t\cdot N=-a^{-3}F
 =-\big(v^{-2}\partial_z^2\kappa+\kappa^3/2\big).
$$
[几何方程与度量](../../LengthGrowth/ActualFlow/LoopMetric.lean)直接用两坐标的导数定义周长，
$$
 L(t)=\int_0^4\sqrt{(\partial_z P_1)^2+(\partial_z P_2)^2}\,dz
 =4(\delta+2t)^{1/4}\ell\big(\tfrac12\log(\delta+2t)\big).
$$
由 $\ell(\tau)-\omega\tau$ 有有限极限和 [ReadClock](../../LengthGrowth/ActualFlow/ReadClock.lean)，除以 $t^{1/4}\log t$ 的极限为 $2\cdot 2^{1/4}\omega>0$。故 $L(t)/t^{1/4}\to+\infty$。[法向速度版本](../../LengthGrowth/ActualFlow/LoopOutcome.lean)也直接给出 $L(t)\ne O(t^{1/4})$。

## 8. 消去切向速度

在归一化时间中解标量常微分方程
$$
 Z_\tau=V(\tau,Z),\qquad V=-A/\ell,\qquad Z(1,u)=u .
$$
由[反射后的漂移正则性](../../LengthGrowth/ActualFlow/LoopDrift.lean)，$V$ 的所有空间导数在正时间联合连续。空间周期性给出每个有限时间窗上的一致有界性和空间 Lipschitz 界。[存在唯一性](../../LengthGrowth/ActualFlow/OdeTrace.lean)给出全局解，且 $Z(\tau,u+4)=Z(\tau,u)+4$。在 Lean 中以 $\tau-1$ 为时间变量，并把速度中的时间截在 $1/2$ 以上。这对 $\tau\ge1$ 没有影响。

为说明参数变换不会退化，取两条轨道之差 $d=Z(\tau,u)-Z(\tau,v)$。一维微积分基本定理给出
$$
 d'=d\int_0^1 V_z\big(\tau,Z(\tau,v)+\lambda d\big)\,d\lambda.
$$
对这个线性方程使用积分因子，再令 $v\to u$，得到[正的参数导数](../../LengthGrowth/ActualFlow/OdeTraceJac.lean)
$$
 Z_u(\tau,u)=\exp\left(\int_1^\tau V_z(\sigma,Z(\sigma,u))\,d\sigma\right)>0 .
$$
重复对积分求导即可[逐阶增加空间正则性](../../LengthGrowth/ActualFlow/OdeTraceSmooth.lean)。因位移是周期函数，$Z$ 是满射，故它给出圆周上的[保向微分同胚](../../LengthGrowth/ActualFlow/OdeTraceDiffeo.lean)。

令 $\gamma(t,u)=P(t,Z(\tau,u))$。由[链式法则](../../LengthGrowth/ActualFlow/LoopChain.lean)和 $P_z=a\ell T$，
$$
 \gamma_t=a^{-3}(-FN+AT)+a\ell T\cdot(-A/\ell)a^{-4}
 =-a^{-3}FN=-(\kappa_{ss}+\kappa^3/2)N ,
$$
这里 $s$ 是物理弧长。[两坐标的时间导数](../../LengthGrowth/ActualFlow/PureTime.lean)均在 $t\ge0$ 成立。新的参数速度是 $vZ_u$，由[弧长微分的变换](../../LengthGrowth/ActualFlow/PureSpace.lean)和 $Z(\tau,4)-Z(\tau,0)=4$，实际周长仍为 $4v$。

## 9. 不用高阶时间估计的光滑性证明

记 $\gamma=(x,y)$，$u$ 为重参数化后的变量，$b=|\gamma_u|>0$。上一步已经构造了[纯法向解](../../LengthGrowth/ActualFlow/PureOutcome.lean)。由反射、复合及参数变换的导数公式，$x,y,b$ 的[所有空间导数](../../LengthGrowth/ActualFlow/SmoothData.lean)联合连续，包括反射接缝。以下论证只用这项性质和运动方程。

对函数 $f$，记 $\mathcal C_m(f)$ 表示每个 $\partial_u^j f$ 都在正时间具有 $m$ 阶联合连续导数。此性质对空间微分、[加法和乘法](../../LengthGrowth/ActualFlow/SmoothRows.lean)封闭。严格正函数的[倒数和平方根](../../LengthGrowth/ActualFlow/SmoothRoot.lean)也保留该性质。这里不需要在无穷远有统一正下界。

若 $\mathcal C_m(x),\mathcal C_m(y)$ 成立，由下式依次得到参数速度、单位切向量、曲率和两阶弧长导数的同一性质，
$$
 \begin{aligned}
 b^2&=x_u^2+y_u^2,\qquad C=x_u/b,\qquad D=y_u/b,\\
 \kappa&=(C D_u-D C_u)/b,\qquad
 \kappa_s=\kappa_u/b,\qquad \kappa_{ss}=(\kappa_s)_u/b .
 \end{aligned}
$$
这些[几何恒等式](../../LengthGrowth/ActualFlow/SmoothFrenet.lean)表明速度两分量也有该性质。将时间积分式对 $u$ 逐次求导，由[微分交换](../../LengthGrowth/ActualFlow/SmoothSwap.lean)可知，每个 $\partial_u^j\gamma$ 的时间偏导和空间偏导都具有 $m$ 阶联合连续导数。于是[连续偏导定理](../../LengthGrowth/ActualFlow/SmoothPair.lean)给出 $\mathcal C_{m+1}(x),\mathcal C_{m+1}(y)$。从 $m=0$ 开始，即得[正时间联合光滑性](../../LengthGrowth/ActualFlow/SmoothMotion.lean)。

最后[重选时间原点](../../LengthGrowth/ActualFlow/SmoothRestart.lean)，取 $\widetilde\gamma(t,u)=\gamma(t+1,u)$。这使得初始时刻也处在光滑区域内。因为 $(t+1)^{1/4}/t^{1/4}\to1$ 且 $\log(t+1)/\log t\to1$，极限常数不变。

**与单位圆参数的对应。** 定理使用实轴上的 $4$ 周期表示。写 $S^1=\mathbb R/\mathbb Z$，取 $\Gamma([u],t)=\widetilde\gamma(t,4u)$。因周期性，这与代表元的选取无关。切向导数与参数速度同时乘 $4$，弧长微分及纯法向速度不变。周长按一整个参数周期计，包含覆盖重数，
$$
 \int_0^1|\partial_u\Gamma|\,du=\int_0^4|\partial_z\widetilde\gamma|\,dz.
$$
实值转角在一周期的增量为零，故总有向曲率为零。

## 核验范围

[曲线定义](../../LengthGrowth/ActualFlow/PureCurve.lean)逐项写出闭合、零转数、浸入、两次弧长微分和纯法向时间方程。[总定理](../../LengthGrowth/ActualFlow/SmoothOutcome.lean)给出全时间联合光滑性与实际周长极限，不需要外加关于解或剖面的存在性假设。只构造一条允许自交的曲线。原始剖面仍使用 64 段有限证书。

[本组核验记录](SmoothFlowExampleVerification.json) · [前一版证明稿](PureFlowExample.md)
