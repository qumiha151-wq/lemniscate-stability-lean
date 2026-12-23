# 以任意内部时刻为零点的物理时钟

[`Interior.shrink` 和 `Interior.clock_inverse`](../../Migration/Carrier/MaterialPhase/PhysicalClock.lean) 固定 $\tau<0$，用膨胀率 $\alpha=1+2a$ 及[同一个常数](../MaterialLabels/README.zh.md) $p$ 定义
$$
 R(t)=\exp\int_\tau^t \alpha(v)\,dv,\qquad
 T(t)=\int_\tau^t \frac{R(v)^4}{p^2}\,dv.
$$
有 $R(\tau)=1$ 和 $T(\tau)=0$。由于 $\alpha>1/2$，当 $t\le\tau$ 时
$$
 0<R(t)\le e^{(t-\tau)/2}.
$$
因而当 $t\to-\infty$ 时尺度趋于零。

## 时间区间

$T$ 把 $(-\infty,0)$ 严格单调地映到含物理时间零的开区间。它在该区间的逆映射光滑，导数为 $1/T'(t)$。这个选取允许在物理时间零的两侧求导，且只使用角度方程在 $t<0$ 的内部正则性。

## 接续证明

[从角度方程到精确材料演化](../MaterialEvolution/README.zh.md)证明周期、联合光滑、浸入及精确演化方程，明确所需的内部正则性。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MaterialPhase.PhysicalClockAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 168 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MaterialPhase/PhysicalClockAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MaterialPhase` 中 224 个声明，其中 179 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
