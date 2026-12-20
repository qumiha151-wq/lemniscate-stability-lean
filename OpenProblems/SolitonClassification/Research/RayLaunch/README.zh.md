# 从初值盒出发的径向段

令 $S\ge1$ 是任意固定弧长。取初值 $k(0)=c,\ F(0)=d,\ v(0)=G(0)=\theta(0)=0$，以 $v=k'$。这里 $F=-X\cdot N,\ G=X\cdot T$。

[`family`](../../SolitonClassification/Ray/ShotFamily.lean) 用已有的全局支撑方程解得到这族轨道。[`angleC`](../../SolitonClassification/Ray/ShotContinuity.lean) 连同四个支撑坐标证明了它们关于 $(c,d,s)$ 的联合连续性，角度取实值提升。

## 选择初值尺度

[`launches`](../../SolitonClassification/Ray/SmallSeeds.lean) 证明，对任意 $\varepsilon>0$，存在 $0<a\le1$ 和 $0<m<\varepsilon$，使得在整个盒子

$$
|c|\le a,\qquad |d|\le a/1000
$$

上有 $|k|,|v|,|F|,|G-s|\le m$，对所有 $0\le s\le S$ 成立。还可要求 $m\le1/2$ 且 $m^3\le a/2000$。关键是与[精确直线解作定量比较](../../SolitonClassification/Ray/StraightFlight.lean)，把 $m$ 取成 $C(S)a$。

## 两对边界

令 $\sigma=\pm1$。

- 当 $\sigma c=a$ 时，[`Launch.c_face`](../../SolitonClassification/Ray/CurvatureFaces.lean) 给出全段 $\sigma k>a/2$ 及末端 $\sigma v(S)>0,\ \sigma F(S)>0$。证明用 $G\ge s/2$，假定尚未穿过 $\sigma k=a/2$，依次积分得到[多项式下界](../../SolitonClassification/Ray/LaunchPolynomials.lean)

$$
\sigma F\ge as^2/8-a/1000,\qquad
\sigma v\ge as^3/24-as/500,\qquad
\sigma k\ge a+as^4/96-as^2/1000>a/2.
$$

  因此严格不等式一直成立。

- 当 $\sigma d=a/1000$ 时，[`Launch.d_face`](../../SolitonClassification/Ray/NormalFaces.lean) 给出统一的 $\delta>0$。对任意 $M\ge S$，只要 $[S,M]$ 上 $|k|\le1/2$ 且 $k(M)v(M)<\delta$，就有 $\sigma\theta(M)<-\delta$。证明用[短段上的支撑量变化界](../../SolitonClassification/Ray/LaunchControl.lean)和[修正能量](../RadialSign/README.zh.md)。

初值盒选好后，$S,a,m,\delta$ 固定。后续把 $M$ 送到无穷时仍使用同一组常数。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Ray.RayLaunchAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 51 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Ray/RayLaunchAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 287 个声明，其中 202 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
