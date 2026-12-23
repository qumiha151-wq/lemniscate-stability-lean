# 从右侧演化得到双侧光滑延拓

[`Tower.extension`](../../Migration/Carrier/Collar/InitialCollar.lean) 处理一列函数 $W_0,W_1,\ldots$，假设如下。

- 每个 $W_j$ 都有任意阶空间导数，各阶导数关于时间和空间联合连续。
- 在开区间 $0<t<h$ 上有 $\partial_t W_j=W_{j+1}$。
- $W_0$ 在 $0\le t<h$ 上保持空间周期 $P>0$。

结论给出保持周期的 $F$，在 $t<h$ 时联合光滑，在 $0\le t<h$ 逐点等于 $W_0$。对于 $t=0$，双侧时间导数恰为 $W_1(0,x)$。

## 端点处的证明

`Tower.trace_cycle` 先在开区间对周期恒等式求导，再用连续性把各阶的周期性传到零点。[周期插值](../PeriodicBorel/README.zh.md)据此构造负时间一侧，匹配全部时间导数。

`Spatial.stitching` 用零点函数相等匹配全部空间导数。`across_zero` 从两侧积分公式推出拼接点的双侧导数。对每一阶重复这个步骤，再由 `glued_smooth` 得到联合光滑性。

负时间一侧仅提供光滑延拓。该定理没有假设反向演化方程可解。

## 接续证明

[方程怎样给出各阶端点导数](../SmoothTraces/README.zh.md)证明光滑复合、空间求导和积分都保留端点所需的正则性。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Collar.InitialCollarAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 835 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Collar/InitialCollarAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Collar` 中 78 个声明，其中 52 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
