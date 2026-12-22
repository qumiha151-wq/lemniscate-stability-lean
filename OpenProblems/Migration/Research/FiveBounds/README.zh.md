# 五个几何量的联合估计

[`five_bounds`](../../Migration/Carrier/Orbit/FiveBounds.lean) 证明右逆位移在标架中的五个量满足同一组估计。设 $H$ 为位移，$Z_H=H_x\overline T$，并用 $H_\tau$ 表示时间速度。对于大小为 $M$ 的强输入，有

| 几何量 | 联合估计 | 界 |
|---|---|---|
| $Z_H$ | 弱 | $KM$ |
| $(Z_H)_x,(Z_H)_{xx},(Z_H)_{xxx},H_\tau$ | 强 | $KM$ |

固定相位与权阶后，$K$ 不依赖长周期中的单元数。`vanish` 证明水平斜率的两个实分量在最后四项中的系数恒为零。这一步把[24 个实分量](../PairedCoordinates/README.zh.md)的界传递给[多项式法向方程](../PolynomialEstimate/README.zh.md)。

## 时间区间的两端

[`actual_trace`](../../Migration/Carrier/Orbit/FieldTrace.lean) 验证五个量在开区间中就是位移的实际微分量。[`trace_time` 和 `trace_inverse`](../../Migration/Carrier/Orbit/ClosedTrace.lean) 用连续性将右逆等式延拓到两个端点，`closed_derivative` 进而识别整段时间上的多项式方向导数。这里的方向导数针对扰动参数，时间导数在端点采用连续迹。

## 接续证明

[长周期上的精确背景解](../ExactBackground/README.zh.md)把统一估计用于一次联合收缩，得到原几何方程的精确背景解。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Orbit.FiveBoundsAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 603 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Orbit/FiveBoundsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Orbit` 中 141 个声明，其中 106 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
