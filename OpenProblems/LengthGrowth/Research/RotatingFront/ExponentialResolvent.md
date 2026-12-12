# 三个指数函数和半轴四阶方程

沿用[紧扰动证明](CompactPerturbation.md)的空间 $H,D$ 和记号。把 $D$ 的零阶分量映入 $H$ 的算子记为 $J$。以下写 $z-A$ 表示 $zJ-A$。所有估计在闭半平面 $\operatorname{Re}z\ge -1/4$ 成立。

* [无漂移逆](../../LengthGrowth/ActualFlow/RowsInverse.lean)给出 $A_0=-\partial_s^4-\tfrac52\partial_s^2-2$ 的预解算子 $R_0(z)=(z-A_0)^{-1}:H\to D$。特别地 $\|\partial_s R_0(z)\|\le61/10$。
* [含漂移逆及高频定理](../../LengthGrowth/ActualFlow/RowsFar.lean)证明对任意 $|\omega|\le1/8$，$A_\infty=A_0-\omega\partial_s$ 在同一半平面有预解算子。对真实线性化 $A=A_\infty+K$，当 $|z|$ 充分大时同样成立。证明没有用到傅里叶变换。
* 对以上逆算子 $R$，Lean 证明 $\|R\|_{H\to D}\le C$，$(1+|z|)\|JR\|\le C$。若 $\|Tv\|\le M(\|v\|+\|v'\|+\|v''\|)$，还有 $\sqrt{1+|z|}\|TR\|\le CM$。所有右边未标注的空间范数均为 $H$ 范数。无漂移、含漂移和高频三种情形可分别取 $C=60,300,600$。

## 为什么值域是闭的

令 $f=(z-A_0)v$。由于 $v(0)=v''(0)=0$，[两次分部积分](../../LengthGrowth/ActualFlow/RowsParts.lean)给出[精确的配方](../../LengthGrowth/ActualFlow/RowsEnergy.lean)

$$
 \langle v,f\rangle = (z+7/16)\|v\|^2+\|v''+(5/4)v\|^2,
$$

其中内积对第二个变量线性。记 $X=\|v\|,Y=\|v''+(5/4)v\|,F=\|f\|$。则 $Y^2+(3/16)X^2\le XF$，且 $\|v'\|^2\le(5/4)X^2+XY$。用 $(X-13Y)^2\ge0$ 和 $X\le(16/3)F$ 得 $\|v'\|\le(61/10)F$。取复数模再用三角不等式给出 $(1+|z|)X\le10F$。由方程恢复四阶导数，由 $\|v'''\|^2\le\|v''\|\|v^{(4)}\|$ 控制三阶导数。[完整估计](../../LengthGrowth/ActualFlow/RowsFourth.lean)为 $\|v\|_D\le60F$，所以单射且值域闭。

## 为什么能解任意右端项

令 $p(a)=a^4+\tfrac52 a^2+2+z$。两个[衰减根](../../LengthGrowth/ActualFlow/RowsRoots.lean) $b,c$ 满足

$$
 b^2,c^2=-5/4\ \pm\sqrt{-7/16-z},\qquad \operatorname{Re}b,\operatorname{Re}c>0.
$$

根号内的实部严格为负，因此这两个平方不同，而且都不在实轴上。对任意实数 $t>0$，有 $p(t)\ne0$。选择 $\alpha,\beta$ 使得 $1+\alpha+\beta=t^2+\alpha b^2+\beta c^2=0$。于是

$$
 v(s)=\frac{e^{-ts}+\alpha e^{-bs}+\beta e^{-cs}}{p(t)}
$$

满足两条边界条件，且 $(z-A_0)v=e^{-ts}$。Lean 直接[构造了这个解](../../LengthGrowth/ActualFlow/RowsModes.lean)。

只需取正整数 $t$。若 $f$ 与所有这些右端项正交，则有限复密度 $e^{-s}f(s)\,ds$ 在 $x=e^{-s}$ 下的每个多项式矩都为零。Weierstrass 逼近和支配收敛推出该密度为零。见[整数拉普拉斯样本的唯一性](../../LengthGrowth/ActualFlow/RowsDensity.lean)。值域稠密又闭，故为全空间。

## 漂移和变系数

漂移的复合范数至多为 $61/80<1$，所以可以对作用在右端项上的算子作 Neumann 反演。对 $K$ 使用前述二阶估计，$\|K(z-A_\infty)^{-1}\|\le300M/\sqrt{1+|z|}$。当 $|z|\ge(600M)^2$，只需再作一次反演。

## Scope

The proof of the constant-coefficient inverse uses a closed-range estimate and density of integer exponentials on the half-line. It also provides uniform control of the drifted resolvent and an unconditional high-frequency inverse for the actual stationary front. These results do not yet decide which low frequencies are exceptional or construct an evolving closed curve.

[Verification record](ExponentialResolventVerification.json)
