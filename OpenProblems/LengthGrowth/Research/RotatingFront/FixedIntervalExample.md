# 自由弹性流中带对数因子的长度增长

**解析证明稿，尚未完成全链条形式化。** 本稿研究 [Miura–Wheeler 第 1.2 节](https://arxiv.org/pdf/2404.12619v3#page=4) 的长度问题。[固定区间主定理](../../LengthGrowth/ActualFlow/PassOutcome.lean) 已给出整条正时间轴上的弱解、初始闭合积分和标量极限，无须再假设空间估计。第 5 节用一条能量不等式替代换时和半群估计。由弱解恢复光滑闭曲线的论证仍需核验。

**拟证命题。** 存在一条转数为零的光滑闭浸入平面曲线，其自由弹性流对所有物理时间 $t\ge0$ 存在，且对某个 $\omega>0$，
$$
 \lim_{t\to\infty}\frac{\operatorname{Length}(\gamma(t))}
 {t^{1/4}\log t}=2\cdot2^{1/4}\omega .
$$
这里 $\omega$ 是剖面参数。允许自交。只构造一个例子，无需指定任意转数。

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

## 5. 反射与正时间光滑性

在 $z=0$ 奇反射，在 $z=1$ 偶反射，继续为 $4$ 周期函数 $w$，满足 $w(z+2)=-w(z)$。四个迹条件使拼接点的零至三阶导数匹配，故反射保留 $H^4$。反射是固定的有界线性操作，也与弱时间微分交换。令
$$
 \ell'=-\int_0^1\left(\ell^{-1}w_z^2+
                        \ell(1-w^4)/2\right)\,dz,\qquad
 A_z=\ell(1/2-wF)+\ell',\quad A(0)=0. \tag{5}
$$
第一式由 $w_z(1)=0$ 得出，第二式由 $G_s$ 得出。$A_z$ 关于两端均偶，在 $[0,1]$ 积分为零，故 $A$ 关于两端均奇且 $2$ 周期。$F$ 与 $w$ 同奇偶性，$A k_s$ 也与 $w$ 同奇偶性。因此 (4) 在整个周期上作为弱方程成立。

这里用一条能量估计直接逐阶提高正则性。记
$$
 w_\tau+\ell^{-4}w_{zzzz}=\Phi,\qquad
 \Phi=-\tfrac12\ell^{-2}(w^3)_{zz}-w^2F+\ell^{-1}A w_z+w/2 .
$$
取 $[s,T]$ 上的任意有限实傅里叶模集合 $I$。反周期性保证只需奇数频率，$\xi_j=j\pi/2$ 满足 $\xi_j^2\ge1$。测试方程给出绝对连续的模系数 $u_j$，满足 $u_j'+\ell^{-4}\xi_j^4u_j=f_j$，$f_j$ 为 $\Phi$ 的对应系数。设 $\alpha=\min_{[s,T]}\ell^{-4}>0$，$E_m(u)=\sum_{j\in I}(1+\xi_j^2)^m u_j^2$。对每个整数 $m\ge0$，
$$
 E_{m+2}(u(t))+\frac{\alpha}{4}\int_s^t E_{m+4}(u)
 \le E_{m+2}(u(s))+\frac4\alpha\int_s^T E_m(f).
 \tag{6}
$$
证明只须逐项乘 $2(1+\xi_j^2)^{m+2}u_j$，用 $(1+\xi_j^2)^2\le4\xi_j^4$ 和配方。[有限频带估计](../../LengthGrowth/ActualFlow/PassBand.lean) 已在 Lean 中核验，适用于任意满足这些模方程的有限族。

取任意 $0<a<T$。已知 $\Phi=w_\tau+\ell^{-4}w_{zzzz}\in L^2(0,T;L^2)$。在 $0<s<a$ 选 $w(s)\in H^4$ 的好切片。对尾带 $N<|j|\le M$ 用 (6) 的 $m=0$ 情形，右端随 $N\to\infty$ 一致趋零。完备性给出 $w\in C([a,T];H^2)\cap L^2(a,T;H^4)$。

设正时间局部已有 $w\in C H^n\cap L^2 H^{n+2}$，$n\ge2$。则 $w_z\in C H^{n-1}$，$w_{zz}\in L^2H^n$。一维 $H^{n-1}$ 是乘法代数，由 $(w^3)_{zz}=6w w_z^2+3w^2 w_{zz}$ 和 (5)，$F,A_z\in L^2H^n$，$A\in L^2H^{n+1}$，故 $\Phi\in L^2H^{n-1}$。在稍大的正时间窗中取 $s<a$ 使 $w(s)\in H^{n+2}$。对尾带用 (6) 的 $m=n-1$ 情形，即得 $C H^{n+1}\cap L^2 H^{n+3}$。归纳到任意阶后，(4)、(5) 的右端对这些空间光滑函数可反复求时间导数，由方程逐次得到联合光滑性。初始闭合只用原来给定的 $w,\ell$ 在零时刻的连续性。

## 6. 从曲率恢复闭合自由弹性流

仍用归一化变量。按逆时针旋转九十度选择法向，令
$$
 \theta(\tau,z)=\ell\int_1^z w(\tau,y)\,dy,\quad
 T=(\cos\theta,\sin\theta),\quad N=(-\sin\theta,\cos\theta),\quad
 X(\tau,z)=\ell\int_0^z T(\tau,y)\,dy .
$$
$w$ 反周期，故 $\theta$ 本身为 $4$ 周期实函数，转数为零。关于 $1$ 的偶反射使 $\theta(2-z)=-\theta(z)$，再由 $\int_1^3 w=\int_0^1 w-\int_0^1 w=0$ 和反周期性得 $\theta(z+2)=-\theta(z)$。所以
$$
 X(\tau,4)=\left(4\ell\int_0^1\cos\theta(\tau,z)\,dz,\ 0\right).
$$
[初始位置条件](../../LengthGrowth/ActualFlow/PassPosition.lean)恰为 $X(0,4)=0$。

对正时间，由 (4)、(5) 直接微分
$$
 \partial_z(-F_s+wA)=\ell'w+\ell w_\tau=\partial_z\theta_\tau .
$$
因 $F_s(1)=A(1)=0$ 且 $\theta(\tau,1)=0$，有 $\theta_\tau=-F_s+wA$。用 $T_z=\ell wN$、$N_z=-\ell wT$ 再微分一次，
$$
 \partial_z(-FN+AT-X/2)=\ell'T+\ell\theta_\tau N=\partial_z X_\tau.
$$
两边的原函数在 $z=0$ 同为零，因为 $F(0)=A(0)=0$。于是
$$
 X_\tau=-FN+AT-X/2.
$$
在 $z=4$，$F=A=0$，故 $\partial_\tau X(\tau,4)=-X(\tau,4)/2$。由初始连续性，$X(\tau,4)=0$ 恒成立。$X$ 因此是光滑的闭浸入，$|X_z|=\ell>0$。上述两次空间微分见 [ReadCompatibility](../../LengthGrowth/ActualFlow/ReadCompatibility.lean)。

取任意 $\tau_0>0$，令 $Z_\tau=-A(\tau,Z)/\ell$，$Z(\tau_0,u)=4u$，先取 $u\in\mathbb R$。由周期性和唯一性，$Z(\tau,u+1)=Z(\tau,u)+4$。变分方程给出 $Z_u>0$，故诱导圆周微分同胚。取
$$
 t=\frac{e^{2\tau}-e^{2\tau_0}}{2},\qquad
 \gamma(t,u)=e^{\tau/2}X(\tau,Z(\tau,u)).
$$
链式法则中伸缩项和切向项分别抵消，得到 $\gamma_t=-e^{-3\tau/2}FN$。放大 $e^{\tau/2}$ 后曲率缩小同一倍，每个弧长导数再缩小同一倍。因此该速度正是 $-(\kappa_{ss}+\kappa^3/2)\nu$，此处 $s$ 改指物理弧长。初始时刻现对应正的归一化时间，曲线光滑。

设 $\delta=e^{2\tau_0}$。实际长度为
$$
 4(\delta+2t)^{1/4}\ell\big(\tfrac12\log(\delta+2t)\big).
$$
由 $\ell(\tau)-\omega\tau$ 有有限极限和 [ReadClock](../../LengthGrowth/ActualFlow/ReadClock.lean)，除以 $t^{1/4}\log t$ 的极限为 $2\cdot2^{1/4}\omega>0$。这给出开头拟证命题的解析论证。

## 核验范围

[整条正时间轴上的弱响应](TwinEstimates.md)以及[固定区间上的存在性](../../LengthGrowth/ActualFlow/PassOutcome.lean)已有机器证明。(6) 已对有限模族核验。第 5 节的反射、傅里叶展开和无限维正则性，第 6 节的曲线恢复和重参数化，仍有步骤需要形式化。**光滑闭曲线的存在性仍是解析证明稿，尚未完成全链条 Lean 核验。** 目前不主张已有同行评审结论。

[本组核验记录](FixedIntervalExampleVerification.json) · [上一版证明稿](CandidateLengthExample.md)
