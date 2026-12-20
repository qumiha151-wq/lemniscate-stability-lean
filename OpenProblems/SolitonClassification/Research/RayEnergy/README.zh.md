# 从一个坐标控制整段轨道

[`Strip.bound`](../../SolitonClassification/Ray/RadialStrip.lean) 与 [`Strip.out`](../../SolitonClassification/Ray/ExitDerivative.lean) 同时解决了两个问题。一个标量约束可以让四个归一化坐标一直很小，而触及这个约束时，轨道一定向外穿过边界。

## 换元和分解

令 $s=r^3$，取 $r\ge1000$。以 $a=k/r,\ b=v/r^2,\ c=F/r^3,\ d=G/r^3-1$ 记归一化坐标。这里的 $a,b,c,d$ 仅用于本节。用点表示对 $r$ 求导后除以 $3r^3$。令 $\delta=r^{-4}$，[原始方程](../../SolitonClassification/Ray/ScaledJet.lean)变为

$$
\dot a=b-\delta a/3,\quad
\dot b=c-a^3/2-2\delta b/3,\quad
\dot c=a+da-\delta c,\quad
\dot d=-\delta d-ac .
$$

取 [`Jet` 的二次型](../../SolitonClassification/Ray/CyclicEnergy.lean)

$$
u=a+b+c,\quad A=u^2,\quad Z=(a-b)^2+(b-c)^2+(c-a)^2,
\qquad E=A+Z,\quad W=E+d^2.
$$

其中 $E=3(a^2+b^2+c^2)$。由[精确导数](../../SolitonClassification/Ray/CyclicVariation.lean)及[交叉项估计](../../SolitonClassification/Ray/CycleResidual.lean)，在 $W\le10^{-18}$ 的区域内有[三个单侧界](../../SolitonClassification/Ray/EnergyErrors.lean)

$$
\dot A\ge 2A-10^{-6}E,\qquad
\dot Z\le -Z+10^{-6}E,\qquad
\dot{(d^2)}\le10^{-6}E.
$$

## 延拓到整个区间

[取 $I=A-Z-d^2$](../../SolitonClassification/Ray/ConeForms.lean)，则 $\dot I\ge E/2$。由于 $W+I=2A$，在上述区域内有[单调性估计](../../SolitonClassification/Ray/ConeMonotone.lean)

$$
W(r)\le W(L)+2A(r).
$$

设 $1000\le L\le R$，$0<q\le10^{-12}$，$W(L)\le10^{-6}q^2$。若 $[L,R]$ 上 $|u|\le2q$，上式给出 $W\le9q^2<10^{-18}$。用首次触边排除离开该区域的可能。若 $|u(R)|=2q$，则 $W(R)\le3A(R)$，故 $A'(R)>0$。

这些估计允许在 [`Window.shooting`](../StoppedShooting/README.zh.md) 中用 $u$ 作为主射击量。到达目标 $u=q$ 还需要验证初值盒两个面上的方向。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Ray.RayEnergyAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 60 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Ray/RayEnergyAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 413 个声明，其中 274 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
