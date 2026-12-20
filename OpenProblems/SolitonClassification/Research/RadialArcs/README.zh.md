# 给定中部角度的长径向弧

[`long_arc`](../../SolitonClassification/Ray/LongArc.lean) 是支撑方程的存在定理。参数盒、边界方向和首次触边条件均在证明内部构造。

## 定理

任取 $0<q\le10^{-13}$。存在 $\delta>0$ 和 $H\ge2000$，使得对所有 $R\ge H$ 及 $|\beta|\le\delta$，存在从反射点出发的全局支撑方程解，满足下列四个条件。

- 用 $s=r^3$ 换元，令 $u(r)=k(r^3)/r+v(r^3)/r^2+F(r^3)/r^3$。整个 $[1000,R]$ 上 $|u|\le2q$，且 $u(R)=q$。
- 在 $s=(R/2)^3$ 处恰有 $\theta=\beta$。这里的中点取在 $r$ 坐标中。
- 对所有 $0\le s\le R^3$，有 $|\theta(s)|\le31q$。
- 在弧长 $R^3$ 处有 $vF/R^5-k^2G/(2R^5)>q^2/30$，即归一化应力与位置的点积严格为负。

给出的 $q$ 范围是证明所用的充分条件。证明没有优化这个常数。

## 证明路线

1. [选择初值矩形](../../SolitonClassification/Ray/EntrySize.lean)。用 $a$ 表示初始曲率半宽，初始法向支撑量半宽取 $a/1000$。
2. 在曲率边界，两端分别进入[增长方向的两个分支](../../SolitonClassification/Ray/SeedCone.lean)。[`Strip.lifetime`](../../SolitonClassification/Ray/ConeLifetime.lean) 给出留在 $|u|\le2q$ 内的时间上界。只要终点超过该上界，就会在保持符号的情况下先触边。
3. 用[连续读数](../../SolitonClassification/Ray/RadialReadout.lean)建立[首次触边条件](../../SolitonClassification/Ray/RadialWindow.lean)和[主参数的边界符号](../../SolitonClassification/Ray/RadialExit.lean)。
4. [`Bench.shoot`](../../SolitonClassification/Ray/RadialShooting.lean) 允许同时指定任意有限个附加方程。只需在主目标已达标的参数闭集上检查它们的连续性和相应面上的符号。以 $\beta-\theta((R/2)^3)$ 为附加方程，用[两端指数估计](../RayWeights/README.zh.md)和[角度射击](../../SolitonClassification/Ray/AngleShooting.lean)完成证明。

该结论给出直径极限去程所需的长弧。回程角度与相位条件将使用可变终点的 `Bench.shoot`，无需把某个初值选成其余参数的连续函数。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Ray.RadialArcsAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 77 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Ray/RadialArcsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 510 个声明，其中 346 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
