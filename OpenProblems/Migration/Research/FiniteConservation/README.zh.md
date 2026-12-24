# 有限正则性下的质量守恒

[`Seed.mass_period`](../../Migration/Carrier/ChartRegularity/FiniteConservation.lean) 证明对每个 `t<0` 和每个起点 `q`，长度为 `2π` 的角度区间上质量密度的积分等于同一个严格正数。它适用于[已构造的图解](../InitialRegularity/README.zh.md)，无需假设物质坐标已无穷光滑。

`Seed.mass_first` 从度量和斜率的偏导数得到质量密度的连续偏导数，再由原方程得到 `∂q I=∂t m`。`primitive_t` 在任意固定空间区间内允许把时间导数移到积分号内。因此从零到 `q` 的质量原函数对时间的导数正好是 `I(t,q)−I(t,0)`，在一整圈后消失。周期性保证结论不依赖积分起点。

`exchange` 还证明只要已知一个方向的连续混合导数，另一个方向的混合导数就存在并相等。

## 接续证明

[归一化度量角与输运公式](../MetricAngle/README.zh.md)构造归一化角度，证明周期、逆映射和时间输运公式。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.ChartRegularity.FiniteConservationAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1124 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/ChartRegularity/FiniteConservationAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.ChartRegularity` 中 240 个声明，其中 184 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
