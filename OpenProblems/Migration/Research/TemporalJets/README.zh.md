# 同一个修正解的时间正则性

[`path_jets` 和 `corrected_jets`](../../Migration/Carrier/ChartRegularity/TemporalJets.lean) 适用于[实际图解](../ActualChart/README.zh.md)给出的同一条路径。取 `k≥2` 且 `J≥k+55`。七个分量对时间求导至 `k−2` 阶后仍与角度变量联合连续。特别地，高度、斜率及二阶空间导数在终点也联合连续。

`joint_size` 在 Fourier 反演中使用一个与角度和时间无关的可积上界。`time_size` 再用 `|ξ|≤N²(1+|ξ|/N²)` 把一次时间微分转化成少一阶的衰减。`TimeClass.inv` 在恢复密度和连续商时允许除以严格正的宽度。

固定 `k` 给出有限阶结论。改变 `k` 时所选的解可以不同。

## 接续证明

[实际图解的切换区间](../InteriorWindow/README.zh.md)把终点的两项误差界推广到同一图解的一整个左邻域。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.ChartRegularity.TemporalJetsAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 216 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/ChartRegularity/TemporalJetsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.ChartRegularity` 中 69 个声明，其中 59 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
