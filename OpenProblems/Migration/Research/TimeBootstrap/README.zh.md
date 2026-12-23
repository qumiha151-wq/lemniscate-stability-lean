# 两个非线性时间方程的同时递推

[`Positive.bootstrap`](../../Migration/Carrier/WaveFlow/TimeBootstrap.lean) 从已经构造出的内部波形 $Y,V$ 出发，证明两者具有任意阶时间正则性。由 `normalized_bounds`，对每个固定 $j$ 有
$$
 |\partial_r^j R_Y|+|\partial_r^j R_V|
 \le C_j |\lambda|h^2 e^{r/2}.
$$
两项分别是归一化高度残差和密度方程残差，$r\le0$。时间端点取左导数。这里取 $|\lambda|<\varepsilon$ 和 $|h|<1$，以便在参数方向求导。

## 只递推两个未知量

记 $H$ 为高度方程完整的非线性右端，$M$ 为密度通量的完整散度。记 $L F=F(0)+h\,\partial_h F(0)$，括号内的零指 $h=0$。修正后的高度和密度对 $h$ 均为一次函数。此前的常数项和一次项抵消给出
$$
 Y_r=L H,\qquad V_r=L M.
$$
`evolves_height` 和 `evolves_mass` 直接验证这两个等式。

[`ratio_regular`、`bend_regular` 和 `current_regular`](../../Migration/Carrier/WaveFlow/NonlinearOperators.lean) 证明，若 $Y,V$ 有 $j$ 阶时间正则性，则真实比例、总二阶导数和通量也有相同正则性。于是 $LH,LM$ 都有 $j$ 阶时间正则性，时间方程同时将 $Y,V$ 提高到 $j+1$ 阶。整个递推不需要逐阶展开分式。

高度、密度残差分别等于 $LH-H$ 和 $LM-M$，因此可应用[闭半轴上的二阶余项界](../TemporalTaylor/README.zh.md)。此处先估计代入 $\theta=nq$ 之前的方程。

## 接续证明

[式（4.6）在任意阶快时间导数下的估计](../AllTimeOrders/README.zh.md)把两条物理估计推广到闭负半轴上的任意阶快时间导数。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WaveFlow.TimeBootstrapAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 60 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WaveFlow/TimeBootstrapAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WaveFlow` 中 1449 个声明，其中 1072 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
