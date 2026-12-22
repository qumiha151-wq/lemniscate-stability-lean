# 初始简单性和长度极限

[`simple_observations`](../../Migration/Carrier/Orbit/HistoryGeometry.lean) 将[精确背景解](../PhysicalProfile/README.zh.md)直接接到 `13 的弦长与长度估计上。给定在稍大时间区间上光滑、正则的周期相位 $Y$，假设它在 $[A,B]$ 上满足相位方程。可以一次选定一列满足自由法向方程的长周期曲线 $X_n$。令 $b$ 表示驻波的平均水平速度，记

$$
Z_n(a,t)=\frac{X_n(na,n^2 t/\kappa)}{nb}.
$$

对每个固定的内部时刻 $A<t<B$，这同一列曲线满足

$$
\sup_a |Z_n(a,t)-Y(a,t)|\le\frac{F}{nb},\qquad
L(Z_n(\cdot,t))\longrightarrow \frac{L(Y(\cdot,t))}{b}.
$$

第一式对充分大的 $n$ 成立。长度极限来自振荡切向量的模，位置收敛本身推不出这个极限。

## 两种简单性结论

- **只选初始时刻**。若 $Y(\cdot,t)$ 在一个半开周期上单射，那么充分大的 $n$ 给出简单的 $Z_n(\cdot,t)$。其他时刻可以有自交。`Histories.initial` 还允许这一时刻有位置一致有界、空间导数趋零的附加层。
- **整段相位都简单**。[`embedded_background`](../../Migration/Carrier/Orbit/EmbeddedPhase.lean) 给出整个开时间区间上统一的弦长下界、速度下界和单射性。`no_crossing` 先按附加层的位置上界选定斜率容许量，随后再选周期数。

`Histories.separation` 说明，一旦后续演化的目标曲线与初始相位满足严格的间距条件，对该目标足够接近的末曲线也满足以实际初始长度为单位的间距要求。构造这样的后续演化及目标曲线仍需独立证明。

## 接续证明

[离开驻波时各阶系数的统一逆](../ClassicalInverse/README.zh.md)开始构造第 12 节所需的单周期离开驻波解。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Orbit.HistoryGeometryAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 707 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Orbit/HistoryGeometryAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Orbit` 中 406 个声明，其中 295 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
