# 用两个显式函数调整闭合条件

[两个修正函数和联合右逆](../../LengthGrowth/ActualFlow/CorrectorJoint.lean)给出一种更短的解析构造。它可以代替[零转数研究稿第 5 节](LogarithmicClosedFlow.md)和[任意转数研究稿第 3 节](AllTurning.md)中专门为闭合条件求解的辅助演化方程。原稿中用来处理一般外力的移动区间右逆仍然需要。

设正端点为 $L(t)=R+\omega t$，$R\ge1$，$0\le\omega\le1$。此处 $t$ 是归一化时间。写 $y=L(t)-x$。在初始时刻的正端圆弧上，曲率为 1，故位置满足 $X(x)=C_+-N(x)$，于是

$$
 c(x)=X(x)\cdot N(R)=C-\cos(R-x),\qquad C=C_+\cdot N(R).
$$

对支集在 $R/2\le x\le3R/4$ 的扰动，转角与位置的线性变化分别是 $\int v$ 和 $\int cv$。任意转数 $n$ 的情形取 $R=L_+(0)=L_0+n\pi/2$，它与 $L_0$ 可比。把修正在负侧取为零，负端没有贡献，正端的这两项与目标转数的奇偶性无关。

## 消去未知圆心

取[光滑函数](../../LengthGrowth/ActualFlow/CorrectorBump.lean) $\zeta$，支集紧含于 $(1/4,1/2)$，积分为 1。令

$$
 \chi(y)=-\frac2R\zeta(y/R),\qquad
 w_0=-\tfrac12(\chi+\chi''),\qquad
 w_1=\left(\chi\sin y-\tfrac12\chi'\cos y\right)'.
$$

两者都只在 $R/4<y<R/2$ 内活动。对 $w_0$，利用 $(\chi'\cos y+\chi\sin y)'=(\chi+\chi'')\cos y$。对 $w_1$，记括号内为 $P$，则

$$
 \cos y\, w_1=(\cos y\,P-\tfrac12\chi\sin y\cos y)'+\tfrac12\chi .
$$

积分区间是 $[0,R]$。所有边界项消失，因而

$$
 \begin{pmatrix}
 \int w_0 & \int w_1 \\
 \int(C-\cos y)w_0 & \int(C-\cos y)w_1
 \end{pmatrix}
 =
 \begin{pmatrix}1&0\\ C&1\end{pmatrix}.
$$

[质量恒等式](../../LengthGrowth/ActualFlow/CorrectorMass.lean)和[余弦矩恒等式](../../LengthGrowth/ActualFlow/CorrectorMoments.lean)对每个 $R\ge1$ 都精确成立。只要位置条件时，单独使用 $w_1$ 即可。需要两项时，给定目标 $(h_0,h_1)$，取 $h_0w_0+(h_1-Ch_0)w_1$。逆矩阵的范数可以依赖于 $|C|$，研究稿中 $C$ 一致有界。

## 使演化误差再小一阶

常系数算子 $A_0=-\partial^4-\tfrac52\partial^2-2$ 在常数和单位频率上的特征值分别是 $-2$ 和 $-1/2$。因此直接令

$$
 v_0(t,x)=e^{-2t} w_0(y),\qquad v_1(t,x)=e^{-t/2}w_1(y).
$$

这两个初始修正随正端点平移。它们在两个端点附近都恒为零。对 $g(t)$ 连续且 $|\omega+g(t)|\le R^{-1}$，令

$$
 \mathcal L_g v = v_t+v_{xxxx}+\tfrac52v_{xx}+2v-g(t)v_x.
$$

在 $v=e^{-\lambda t}w(y)$ 上，结果为 $e^{-\lambda t}$ 乘以

$$
 w^{(4)}+\tfrac52 w''+(2-\lambda)w+(\omega+g)w'.
$$

对 $w_1$ 展开后，所有不含截断函数导数的项都消失。对 $w_0$，零阶项本身消失。于是对 $j=0,1$，四阶以内的空间导数和时间导数均为 $O(e^{-t/2}/R)$，而 $\mathcal L_gv_j=O(e^{-t/2}/R^2)$。在权重 $e^{\eta t}$ 下，$\eta\le1/8$，对 $0<x<L(t)$ 与全部 $t>0$ 积分得到

$$
 \|v_j\|_X\lesssim R^{-1/2},\qquad
 \|\mathcal L_g v_j\|_Y\lesssim R^{-3/2}.
$$

Lean 证明了各项平方积分的可积性和显式上界。见[单位频率项](../../LengthGrowth/ActualFlow/CorrectorMain.lean)与[零频率项](../../LengthGrowth/ActualFlow/CorrectorMassTransport.lean)。对研究稿的截断曲率，非局部项被系数 $K'$ 截断，在 $K'$ 非零处从左积分看不到这两个修正。它们在 $x\le L(t)/4$ 的所有空间导数都为零。在其余区域 $K=1$，应取 $g(t)=G[K](L(t))$。零转数稿式（9）和任意转数稿式（3）的指数小量足以给出上述漂移误差界。为满足 Lean 中的连续性条件，可将漂移系数在负时间延拓为初始值。

## 从近似解到精确的联合右逆

假定 $\mathcal L$ 已有一致有界的右逆 $P$，且闭合映射的线性化 $\beta$ 满足 $\|\beta\|\lesssim\sqrt R$。把上述初始响应校正为单位阵，记相应的算子为 $V$。则 $\beta V=I$，$\|V\|\lesssim R^{-1/2}$，$\|\mathcal LV\|\lesssim R^{-3/2}$。置

$$
 W=V-P\mathcal LV,\qquad
 u=Pf+W(\beta W)^{-1}(h-\beta Pf).
$$

因为 $\mathcal LW=0$ 且 $\|\beta W-I\|\lesssim R^{-1}$，对充分大的 $R$ 可逆，得到

$$
 \mathcal Lu=f,\qquad \beta u=h,\qquad
 \|u\|_X\lesssim \|f\|_Y+R^{-1/2}|h|.
$$

与原式（14）相比，外力前的 $\sqrt R$ 消失。这个改进针对方程与闭合约束的子系统。端点运动方程中的 $\Gamma$ 仍带有 $\sqrt{L_0}$ 的因子。这部分是条件推论。Lean 给出[一般实 Banach 目标空间的代数定理](../../LengthGrowth/ActualFlow/CorrectorVector.lean)，[两列的范数界](../../LengthGrowth/ActualFlow/CorrectorColumns.lean)，以及将其结合的 `joint_inverse`，取 $r=\sqrt R$ 即可。

## Verification boundary

The theorem `two_controls` constructs the two initial variations and verifies their triangular response for every observation equal to $C-\cos(R-x)$ on the active interval. It includes the moving support, derivative estimates and weighted residual estimates for the stated drift model. The algebraic correction assumes a right inverse for the equation without closure constraints. Identifying the estimates with the full moving-domain operator, constructing that inverse and solving the nonlinear problem remain separate steps. The [fixed half-line result](WeightedInverse.md) supplies one ingredient for this construction. Its auxiliary function $v$ is the weak time derivative of $Ju$. No zero initial trace is imposed.

[Verification record](ExactClosureVerification.json)
