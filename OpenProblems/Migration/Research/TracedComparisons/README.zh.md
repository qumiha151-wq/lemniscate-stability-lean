# 到时间端点的联合正则性

[三段的端点等式](../CommonUnits/README.zh.md)只说明各自指定的边界值相同。这里证明可以选到真实解，使这些边界值也是沿时间趋近时得到的极限。

## 需要保留什么

[`SpatialTrace`](../../Migration/Carrier/Junction/SpatialTraces.lean) 要求空间导数关于时间和位置联合连续，时间变量包括两个端点。`HasVelocity` 要求开区间内的时间导数有连续延拓。每段同时具有这两个性质就记为 `RegularPiece`。接缝左右的速度延拓暂时分别处理。

* [`traced_projection`](../../Migration/Carrier/Junction/TracedHistory.lean) 对长时间段保留空间导数、速度、单周期投影、无自交和末态估计。低频平移项通过其傅里叶级数得到连续性，正阶空间导数来自斜率估计。时间导数取耦合方程中记录速度的第五个分量。
* [`choose_first` 和 `choose_last`](../../Migration/Carrier/Junction/TracedComparisons.lean) 分别为微观与宏观两段选出同样带端点信息的解。仅用四阶导数的一阶傅里叶界就能延伸到第五阶空间导数。由真实向量方程可把时间导数写成连续的空间导数、切向系数和速度倒数的组合。

每段内都得到五阶空间导数的连续性。原参数下相邻两段的切向速度未必相同，仍需处理接缝处的参数选择。

## 接续证明

[同一时钟上的一条浸入曲线](../AssembledFamily/README.zh.md)把各段的实际端点等式和联合连续性用于同一条轨道，保留严格分离和全程正则性。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Junction.TracedComparisonsAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 811 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Junction/TracedComparisonsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Junction` 中 52 个声明，其中 35 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
