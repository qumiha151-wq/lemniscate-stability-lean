# 同一时钟上的一条浸入曲线

[`assembled_family`](../../Migration/Carrier/Junction/AssembledFamily.lean) 从[三个匹配的时间段](../CommonUnits/README.zh.md)得到一条定义在整个闭时间区间上的曲线。空间一至五阶导数和位置都关于时间、位置联合连续，两个接缝也包括在内。每个时刻曲线闭合，空间导数处处非零。

## 怎样拼接

1. [`continue_regular`](../../Migration/Carrier/Junction/SharedClock.lean) 先固定微观时长，再取足够大的周期数。第二段初值严格取第一段的重标度末态，同时保留各段的速度极限。
2. [`regular_outcomes`](../../Migration/Carrier/Junction/ImmersedTriples.lean) 保证三个闭区间上都没有零速度。早期起点用无自交的弦长下界，第一处接缝用后段起点的正则性。
3. [`Triple.assemble` 和 `Across.immersion`](../../Migration/Carrier/Junction/AssembledFamily.lean) 平移最后一段的时间坐标，使三个区间依次为 $[a,0]$、$[0,b]$、$[b,b+S]$。共同端点处曲线作为参数函数相等，故五阶以内的空间导数相等，可在闭集并上拼接。

## 保留的几何信息

对每个足够大的周期数，`Event` 给出共同的无自交初始曲线、时间和分隔线，末态和初态间的投影距离严格大于初始总长度的指定倍数，且有统一的正余量。

假设沿用相位分离、光滑参考流与单周期松弛。自由情形在三个开区间内满足同一方程。带惩罚时首段仍为自由流。这里还没有证明原参数下的时间导数穿过接缝连续。

## 接续证明

[接缝时刻的法向速度](../NormalPassages/README.zh.md)证明投影后的双侧导数存在，速度差只能沿切向。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Junction.AssembledFamilyAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 814 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Junction/AssembledFamilyAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Junction` 中 122 个声明，其中 77 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
