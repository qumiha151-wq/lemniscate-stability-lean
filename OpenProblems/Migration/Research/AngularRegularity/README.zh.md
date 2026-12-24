# 同一个负时间解的全部角向导数

[`speed_source`、`speed_order` 和 `flux_order`](../../Migration/Carrier/OppositeHeat/AngularRegularity.lean)先处理非线性项。若 `u=Wₓ/W` 的第 `j` 阶加权傅里叶系数在一个闭时间区间上一致可求和，则 `v−2c² Re u` 的空间导数也有同阶界。这个差是周期函数，取空间原函数后得到第 `j+1` 阶界。把减去的项加回去，速度 `v` 和低阶通量都保留第 `j` 阶界。

[`initial` 和 `all_moments`](../../Migration/Carrier/OppositeHeat/AngularRegularity.lean)从已有的连续二阶空间导数出发。每次先把 `[a,b]` 扩大为 `[a−1,b/2]`，再用共轭热方程的一阶增益回到原区间。只要求 `a≤b<0`，同一个解因此具有任意阶空间矩。

[`field_slab` 和 `field_rows`](../../Migration/Carrier/OppositeHeat/AngularRegularity.lean)用 `Wₓ=uW` 逐阶恢复应力本身。这里的结论包括所有角向导数关于时间和角度的联合连续性。更高的时间导数以及原坐标下的正则性另行证明。

## 接续证明

[转折点和周期平均](../TurnAndMean/README.zh.md)在固定转折点确定速度和伸缩率，再用周期平均计算尺度导数。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.OppositeHeat.AngularRegularityAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1129 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/OppositeHeat/AngularRegularityAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.OppositeHeat` 中 21 个声明，其中 19 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
