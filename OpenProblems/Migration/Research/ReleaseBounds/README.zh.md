# 长周期曲线上的实际离开项

[`release_value`](../../Migration/Carrier/Release/LocalizedHeight.lean) 证明实际加入的位移为

$$
H(\tau,x)=Z(s,y)N(x)\,v_r\!\left(|Z(s,y)|^{-4}\tau,x\right),
\qquad y=x/N,\quad s=\kappa\tau/N^2 .
$$

这里 $Z=\partial_yY$，$r$ 是[平方根振幅参数](../PrescribedExit/README.zh.md)。这就是式（12.3）。[`release_bounds`](../../Migration/Carrier/Release/ReleaseBounds.lean) 对每个固定权阶 $j$ 证明式（12.4）的第一组估计。在时间上确界和时间积分两种傅里叶范数中，$H$ 的 $j+4$ 阶范数和 $\partial_\tau H$ 的 $j$ 阶范数各自至多 $C_j r^2$。常数与周期数和物理区间长度无关。

## 时间端点与链式法则

1. [`damp_factor`](../../Migration/Carrier/Release/CompactifiedClock.lean) 令 $z=(1-\tau)^{-1}$，把指数衰减光滑地延伸至 $z=0$。`core_past` 从位移中精确提出 $r^2z^2$。
2. [`scan_fields`](../../Migration/Carrier/Release/PhysicalTrace.lean) 同时处理实际绕线与冻结慢变量的单周期。物理空间导数为 $\partial_x+N^{-1}\partial_y$，物理时间导数为 $z^2\partial_z+\kappa N^{-2}\partial_s$。对提取出的权重求导还产生 $2z$ 倍余项。
3. `trace_motion` 验证空间周期性和实际可微性。`release_space` 结合[任意连续路径上的估计](../LocalizedExpansion/README.zh.md)，对任意固定阶空间导数给出同样的界。

[原始方程的完整估计](../PhysicalEstimates/README.zh.md)用冻结时的精确抵消取得额外的 $1/N$。

## 接续证明

[冻结抵消与额外的逆周期因子](../LocalizedDefect/README.zh.md)通过两次积分导数提出振幅和逆周期因子，给出多项式误差的两种时间范数估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Release.ReleaseBoundsAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 730 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Release/ReleaseBoundsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Release` 中 195 个声明，其中 138 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
