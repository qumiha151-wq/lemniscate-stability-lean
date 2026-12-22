# 精确指定末端负模投影

[`Branch.normalized_branch`](../../Migration/Carrier/Departure/PrescribedExit.lean) 在同一条古解上选择截面。对每个充分小的正数 $d$，选择参数 $a=\operatorname{cut}(d)$ 后有

$$
\int_0^{2\pi}\phi(x)v_a(0,x)\,dx=d,
\qquad \int_0^{2\pi}\phi(x)^2\,dx=1.
$$

因此末端在负特征空间上的正交投影恰为 $d\phi$。`Branch.Matches` 同时给出整个过去时间区间的原始几何方程和末端的严格拉直判据。

## 怎样确定截面

[`Branch.projection`](../../Migration/Carrier/Departure/ExactProjection.lean) 把真实投影写成 $a^2 M(a)$。其中 $M$ 在零点光滑，$M(0)=\delta>0$，$\delta$ 是固定展开的一次项系数。

`Branch.coordinate` 对 $a\mapsto a\sqrt{M(a)}$ 使用局部逆函数定理。将 $\sqrt d$ 代入这个光滑逆函数即得所求截面。光滑性针对带符号的平方根坐标。`Branch.prescribed` 给出 $a^2\le 2d/\delta$。

## 归一化后仍然成立的估计

- `Branch.normalized_estimate` 在末端位移、四个空间导数和时间导数上分别给出二阶误差。一次项为 $d(\phi,\phi',\phi'',\phi''',\phi^{(4)},\lambda\phi)$，误差至多 $C d^2$。
- `Branch.decay_prescribed` 将[任意阶混合导数估计](../AncientDecay/README.zh.md)写成 $C_{ij}d\,e^{\lambda t}$，对所有 $t\le0$ 成立。

这就落实了文稿式（12.1）之前的投影条件以及式（12.1）。后续还需要构造正时间延拓，并完成与长周期演化的比较。

## 接续证明

[长周期上的双相位展开与时间积分](../LocalizedExpansion/README.zh.md)把均匀估计推广到任意连续参数路径，利用时间权重同时控制上确界和积分。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Departure.PrescribedExitAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 719 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Departure/PrescribedExitAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Departure` 中 729 个声明，其中 547 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
