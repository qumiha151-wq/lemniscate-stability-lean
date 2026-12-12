# 从实际截断误差出发的第一次修正

[主定理 first_correction](../../LengthGrowth/ActualFlow/SeedMain.lean) 把[仿射方程](AffineEquation.md)右端在零扰动处的值送入[带闭合约束的求解器](InitialLoop.md)。它同时给出长度修正、弱线性方程的响应和精确闭合的初始曲线。以下时间都是归一化时间。

## 定理

存在一个实际的定态前沿 $U$，速度 $0<\omega<1/8$。可选任意小的正权重 $0<\eta<\omega/256$，使以下结论对所有充分大的初始四分之一长度 $R$ 成立。记 $L=R+\omega t$，$t\ge0$。把 $b=0$ 和 $u=0$ 同时代入仿射系统，所得加权右端为
$$
 g_R(t,x)=e^{\eta t}\big[\mathcal B(K_L)(x)+G[K_L](L)\partial_L K_L(x)\big].
$$
长度导数固定空间位置。该式在区间外自动为零。[SeedZero](../../LengthGrowth/ActualFlow/SeedZero.lean) 证明此式与完整右端精确相等。

存在与 $R$ 无关的常数 $F,J,K,\rho>0$，使得
$$
 \|g_R\|_{L^2(dt\,dx)}^2\le F e^{-R/64},
 \qquad \sqrt R\|g_R\|_2\le \frac{\rho}{2R}.
$$
[第一次长度修正](../../LengthGrowth/ActualFlow/ScaleLength.lean) 满足
$$
 b_1(0)=0,\quad b_1'=-G[K_L](L)-\omega,\quad
 \sup_{t\ge0}|b_1(t)|\le J e^{-R/128}\le\tfrac12 .
$$
其导数的绝对值在正半轴可积，积分也有同阶上界。

[Response.seed_equation](../../LengthGrowth/ActualFlow/SeedResponse.lean) 说明，对同一个 $g_R$，含两个校正模式的加权线性方程在移动区间上几乎处处成立。对正则场 $Y$、连续时间代表 $U_0$ 和两个模式的系数 $z$，有
$$
 \|Y\|+\sup_t\|U_0(t)\|+\frac{\|z\|}{\sqrt R}
 \le 2K(\sqrt F+1)e^{-R/128}.
$$
这里的范数及时间代表见 [Response](../../LengthGrowth/ActualFlow/ArcResponse.lean)。校正后的初始曲率保留了 $K_R$ 的总积分，满足**精确**的位置方程，并产生周期为 $4R$ 的单位速 $C^1$ 闭曲线。

## 证明的关键

* [ScaleDrift](../../LengthGrowth/ActualFlow/ScaleDrift.lean) 和 [ScaleResidual](../../LengthGrowth/ActualFlow/ScaleResidual.lean) 比较截断前沿和原前沿。非局部积分至多多出一个长度因子。右端逐点不超过 $C(1+L)e^{-L/64}$。
* [ScaleJoint](../../LengthGrowth/ActualFlow/ScaleJoint.lean) 给出联合连续性和支集。[ScaleLoad](../../LengthGrowth/ActualFlow/ScaleLoad.lean) 把逐点界平方后先积空间，再积时间。正速度使时间权重能被指数衰减吸收。
* [SeedPosition](../../LengthGrowth/ActualFlow/SeedPosition.lean) 证明初始位置误差不超过 $e^{-R/128}$。[SeedSmall](../../LengthGrowth/ActualFlow/SeedSmall.lean) 保留了比求解器所需更强的小量预算。闭合使用同一响应的初始迹，无须事后改动曲线。

## 还差什么

这里求解的是将非线性右端固定在 $(0,0)$ 所得的第一步。将右端更新到一般的 $(b,u)$ 后，还需要在弱解空间证明收敛、正时间光滑性以及演化中的几何重构。

[Lean 核验记录](FirstCorrectionVerification.json) · [伸缩误差](LinearGap.md) · [几何通量](ClosureFlux.md)
