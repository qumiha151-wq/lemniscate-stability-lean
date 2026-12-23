# 角向级数的分部求和

[`cosine_bound` 和 `finite_waves`](../../Migration/Carrier/SpatialDifference/AngularSummation.lean) 将[频率差分](../HeatSymbolDifferences/README.zh.md)转化为角向衰减。对绝对可和的复序列 $f_i$，若 $j<h$ 时 $|\Delta^j f_0|\le A$，则任意相位 $u$ 都有
$$
 (2|\sin q|)^h\left|\sum_{i\ge0}\cos(u+2iq)f_i\right|
 \le 2^h A+\sum_{i\ge0}|\Delta^h f_i|.
$$
式中 $i$ 是整数下标。平移相位即可得到正弦的估计。有限序列在右端补零，所有左端边界项均计入右侧第一项。

## 截断也参与差分

[`sample_bound`](../../Migration/Carrier/SpatialDifference/SampledCutoff.lean) 对光滑函数的等距取样反复使用中值估计，证明第 $j$ 阶差分至多为步长的 $j$ 次方乘以第 $j$ 阶导数的上界。`cutoff_jet` 将其应用于式（4.8）使用的实际光滑截断，包括穿过截止点的取样区间。

## 接续证明

[式（4.9）的局部傅里叶估计](../LocalizedOddFields/README.zh.md)两次相邻频率差分同时控制高度、斜率和二阶导数。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.SpatialDifference.AngularSummationAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 19 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/SpatialDifference/AngularSummationAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.SpatialDifference` 中 150 个声明，其中 127 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
