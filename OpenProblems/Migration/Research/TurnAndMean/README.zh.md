# 用固定转折点和周期平均确定时间系数

[`field_t`、`point_x` 和 `point_t`](../../Migration/Carrier/OppositeHeat/TurnAndMean.lean)把应力和位置的时间导数写在同一个度量角上。令 `W` 为应力，`P` 为位置，则 `Pₓ=W/c`、`Wₜ=JW`，其中 `J` 是导数商方程的通量。

[`slope_nonzero`](../../Migration/Carrier/OppositeHeat/TurnAndMean.lean)证明每个转折点都有 `Re Wₓ≠0`。原点在变换下固定，且 `Re W(t,0)=0`。因此

* [`scale_origin`](../../Migration/Carrier/OppositeHeat/TurnAndMean.lean)由水平位置方程得到 `α=−c Re Wₓ(t,0)`。
* [`speed_origin`](../../Migration/Carrier/OppositeHeat/TurnAndMean.lean)由 `Re Wₜ(t,0)=0` 得到 `v(t,0)=−Re((J−vu) W)(t,0)/Re Wₓ(t,0)`。右边去掉输运项后的通量只含已知量。
* [`rate_average`](../../Migration/Carrier/OppositeHeat/TurnAndMean.lean)由 `v−2c² Re u` 的周期性得到 `c′/c` 等于 `2α+2c² Re(u²)` 的一圈平均值。

最后用 [`rest_formula`](../../Migration/Carrier/OppositeHeat/TurnAndMean.lean)从原点积分，即可恢复任意角度的速度。

## 接续证明

[度量角下的时空光滑性](../SmoothAngle/README.zh.md)用四个量同时归纳，证明度量角下同一个解的所有时空导数存在且连续。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.OppositeHeat.TurnAndMeanAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1130 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/OppositeHeat/TurnAndMeanAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.OppositeHeat` 中 47 个声明，其中 39 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
