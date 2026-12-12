# 自由弹性流中带对数因子的长度增长

**解析证明稿，尚未完成全链条形式化。** 本稿研究 [Miura–Wheeler 第 1.2 节](https://arxiv.org/pdf/2404.12619v3#page=4) 的长度问题。采用本项目已核验的旋转剖面和带初始位置约束的响应族。下文把后续解析论证完整写出，供同行检查。主要待核验处是第 3 节的空间余项估计、第 4 至 6 节的弱解换元、正则性和几何实现。[Lean 中的弱解结论](../../LengthGrowth/ActualFlow/ReadOutcome.lean)仍以式 (1) 为前提。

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
其余各项是 $D_b^4 f,D_b^2 f,D_b f,f$ 乘有界系数，见[线性化公式](../../LengthGrowth/ActualFlow/ShortLinearized.lean)。由 (2)，第一个余项和它的 $b$ 偏导逐点均不超过 $C(1+L)e^{-L/64}$。原函数内的 $m$ 来自换元，求导时包括它的导数。最后一个余项利用
$$
 \rho(L+b,mx)=m^{-1}\rho(L,x)
$$
及同一支撑条件。对这个项只对 $\rho(\ell,mx)(K(mx)-1)$ 求 $b$ 偏导，$G_g$ 的差使用第 1 节的速度差界。

合并首尾两项，空间 $L^2$ 范数至多 $C\sqrt L(1+L)e^{-L/64}$，差值至多再乘 $\sqrt R\,d$ 和一个固定常数。由于 $2\eta/\omega<1/128$，
$$
 e^{-L/64}\le e^{-L/128}e^{-2\eta\tau}.
$$
又有 $1\le R\le L$，故多项式因子可被剩下的指数吸收。这两项各自满足 (1)。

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
这里利用 $\|p\|_2\le C$ 以及 $\|\Delta p\|_2\le C|\Delta b|$，避免了另一份长度损失。

综上，若 $\mathcal N_g(x)=N_K(U)(mx)$，则
$$
 \|\mathcal N_g\|_2\le C(1+\sqrt L)Y^2,\qquad
 \|\Delta\mathcal N\|_2\le C(1+\sqrt L)(YZ+|\Delta b|Y^2).
$$
代入 (3) 和 $|\Delta b|\le C\sqrt R\,d$ 即得 (1)。整个论证只在几乎每个时间切片中进行。

### 3.3 闭球上的不动点

乘 $e^{\eta\tau}$ 再取时空 $L^2$ 范数。[ReadEnvelope](../../LengthGrowth/ActualFlow/ReadEnvelope.lean) 的核心是 $\int_0^\infty(1+\sqrt L)^2 e^{-2\eta\tau}d\tau\le C R$。由此
$$
 \|\mathcal R_0\|_\eta\le C R^{-3/2},\qquad
 \|\mathcal R_g-\mathcal R_j\|_\eta\le C R^{-1/2}d .
$$
所以 $R$ 足够大时，前者至多 $1/(4R)$，后者至多 $d/4$。另两项各占八分之一。把完整右端乘权重，在移动区间外置零，得到一个自映射，零输入范数至多 $1/(2R)$，Lipschitz 常数至多 $1/2$。球内唯一不动点给出所需弱解。这里的唯一性仅限于该外力球。

## 4. 从移动区间转到固定区间

以下只用不动点对应的 $u,b,\ell$。在任意有限时间窗 $(0,T)$ 上，$u$ 及其前四阶空间弱导数都在移动区域的 $L^2$ 中，见 [ReadEnergy](../../LengthGrowth/ActualFlow/ReadEnergy.lean)。[ReadSlice](../../LengthGrowth/ActualFlow/ReadWeak.lean) 的一、二阶代表在空间连续，故在开区间内部对一阶代表积分再取端点极限，导数关系延至闭区间的积分关系。三阶代表绝对连续。因此几乎每个切片属于 $H^4$。时间分量 $q_u$ 是弱导数，见 [ReadTime](../../LengthGrowth/ActualFlow/ReadTime.lean)。其局部时空 $L^2$ 性来自[加权解的时间分量和两个连续校正项](../../LengthGrowth/ActualFlow/ReadDot.lean)。单独的逐时 $L^2$ 性不能替代这一点。

令 $z=x/L=s/\ell$，$0<z<1$，$w(\tau,z)=K_\ell(\ell z)+u(\tau,Lz)$。给定任意光滑紧支测试函数 $\phi(\tau,z)$，用 $\phi(\tau,x/L)/L$ 的零延拓作为原弱式测试函数。其时间导数为
$$
 L^{-1}\phi_\tau-\omega L^{-2}(\phi+z\phi_z).
$$
换元后对 $z$ 积分分部，得到
$$
 \partial_\tau[u(\tau,Lz)]=q_u(\tau,Lz)+\omega z\,u_x(\tau,Lz).
$$
在归一化弧长坐标下写 $k(\tau,s)=w(\tau,s/\ell)$。原弱方程连同第 2 节的三个余项和[另外两项](MovingTerms.md)给出
$$
 q_u=B(k)(s)+G_g\rho(\ell,s)(K(s)-1)
           +(-G_g/m-\omega)z\,u_x .
$$
这里的 $B(k)$ 全部按 $s$ 求导。此等式在区间内部几乎处处成立。具体而言，$k^{(i)}=K_\ell^{(i)}+m^{-i}J_i(\tau,x)$，$J_i$ 是 $u$ 的空间导数代表。展开 $G$ 只需一次分部积分。将这些导数代表代入 $B$，用 $B(K)=0$、$U(0)=0$ 和第 3 节的多项式恒等式即得。第四阶的运算仅是线性组合，无需对弱解假设全实轴 $C^4$。

$K_\ell(\ell z)$ 的时间导数包含 $\ell'\rho(\ell,s)(K(s)-1)$，与上式的 $G_g$ 项抵消。因此
$$
 w_\tau=-F_{ss}-w^2F+A k_s+w/2,\quad
 A=G[k](\ell z)+z\ell',\qquad
 F=\ell^{-2}w_{zz}+w^3/2. \tag{4}
$$
这里 $F_{ss}=\ell^{-2}F_{zz}$、$k_s=w_z/\ell$。每个有限时间窗上 $\ell$ 有正下界和有限上界，$\ell'$ 有界，故 $w\in L^2(0,T;H^4)$，$w_\tau\in L^2(0,T;L^2)$。内侧迹给出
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

这里给出正则性推导，以免预设所构造的解已光滑。首先，周期 $w$ 有 $C([0,T];H^2)$ 代表。确实，取任一傅里叶频带投影 $P=P_{N<|n|\le M}$ 和一个 $w(\tau_*)\in H^4$ 的时刻。各模系数绝对连续，微分其带权平方和并积分可得
$$
 \sup_{0\le\tau\le T}\|Pw(\tau)\|_{H^2}^2
 \le\|Pw(\tau_*)\|_{H^2}^2+
 2\|Pw\|_{L^2H^4}\|Pw_\tau\|_{L^2L^2}.
$$
右边随 $N\to\infty$ 一致趋零。因 $u$ 和 $u_x$ 联合连续，该代表与给定初始切片一致。

再令 $d\sigma=\ell^{-4}\,d\tau$。在每个有限时间窗上这是正则换时。将 $-\ell^{-4}\partial_z^4 w$ 移到左边，得
$$
 w_\sigma+\partial_z^4 w=\Phi(w,\ell).
$$
对每个整数 $n\ge2$，右边是从 $H^n\times(0,\infty)$ 到 $H^{n-2}$ 的光滑映射，限制在上述对称子空间上。为看清这一点，$(w^3)_{zz}$ 只用两阶导数。式 (5) 中 $\ell'$ 为积分泛函，$A$ 为零均值导数的定起点原函数，属于 $H^{n-1}$。一维 $H^1$ 嵌入 $L^\infty$，$H^m$ 在整数 $m\ge1$ 时为乘法代数。$n=2$ 时含二阶导数的乘积用 $L^2$ 乘 $L^\infty$ 即可。

逐个傅里叶模解一阶时间方程得到 Duhamel 公式。乘子 $e^{-h(\pi j/2)^4}$ 给出
$$
 \|e^{-h\partial_z^4}f\|_{H^{n+1}}
 \le C(1+h^{-3/4})\|f\|_{H^{n-2}},\quad h>0.
$$
这是把 $(1+\xi^2)^{3/2}e^{-h\xi^4}$ 取上确界。奇性可积，故从连续 $H^n$ 解得到离起始时刻任意正距离上的连续 $H^{n+1}$ 解。积分项的连续性可先截去长度 $\delta$ 的末段，再用 $O(\delta^{1/4})$ 控制该段。迭代得正时间所有空间阶。用 (4)、(5) 递推时间导数，得到联合光滑性。此论证只用有限的 $\tau$ 时间窗，即使总 $\sigma$ 时间有限也适用。

## 6. 从曲率恢复闭合自由弹性流

仍用归一化变量。按逆时针旋转九十度选择法向，令
$$
 \theta(\tau,z)=\ell\int_1^z w(\tau,y)\,dy,\quad
 T=(\cos\theta,\sin\theta),\quad N=(-\sin\theta,\cos\theta),\quad
 X(\tau,z)=\ell\int_0^z T(\tau,y)\,dy .
$$
$w$ 反周期，故 $\theta$ 本身为 $4$ 周期实函数，转数为零。关于 $1$ 的偶反射使 $\theta(2-z)=-\theta(z)$，再由反周期性和 $\theta(3)=0$ 得 $\theta(z+2)=-\theta(z)$。所以
$$
 X(\tau,4)=\left(4\ell\int_0^1\cos\theta(\tau,z)\,dz,\ 0\right).
$$
初始位置条件恰为 $X(0,4)=0$。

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

取任意 $\tau_0>0$，令 $Z_\tau=-A(\tau,Z)/\ell$，$Z(\tau_0,u)=4u$，$u\in\mathbb R/\mathbb Z$。光滑周期向量场在每个有限窗上生成圆周微分同胚，且 $Z_u>0$ 由线性变分方程得到。取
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

本稿引用的 Lean 文件分开核验。由逐时界 (1) 推出不动点、正时间重启后的标量极限、局部时间导数的平方可积性以及若干几何恒等式已有机器证明。第 3 节证明 (1) 的组合估计、第 4 至 6 节中从弱解推出光滑闭曲线并验证几何演化的整体论证仍是人工数学证明稿。**目前没有一条无附加假设的 Lean 定理断言存在这条反例曲线。** 也未据此断言该结论已获同行评审。

[本组 Lean 核验记录](CandidateLengthExampleVerification.json) · [前一组定理](MovingTerms.md)
