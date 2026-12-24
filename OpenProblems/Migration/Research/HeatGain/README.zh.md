# 正向和反向扩散在同一内区间上的估计

[`forward`、`backwards` 和 `interior_gain`](../../Migration/Carrier/OppositeHeat/HeatGain.lean)处理散度形式的源项。在闭时间区间 `[a,b]` 内取 `[c,d]`，其中 `a<c≤d<b`。若扩散系数的绝对值不小于 `D>0` 且符号固定，那么对每个非零频率 `n`，解的第 `j` 阶加权系数再乘 `|n|` 后受

`((b−a) Bₙ + Aₙ) / (D min(c−a,b−d))`

控制。这里 `Aₙ` 和 `Bₙ` 分别是解和通量的第 `j` 阶可求和上界。方程里的空间导数只消耗扩散提供的两个频率因子中的一个。零频率沿用原有的连续性界。

[`conjugate_gain`](../../Migration/Carrier/OppositeHeat/HeatGain.lean)把 `X` 分成 `X+conj X` 和 `X−conj X`，前者从左端估计，后者从右端估计，然后在同一内区间上相加。这样，`Xₜ=α(t) conj Xₓₓ+Fₓ` 在 `α≥D` 时就得到完整的一阶空间增益。估计只用该闭区间上的信息。

## 接续证明

[所有角向导数](../AngularRegularity/README.zh.md)证明速度和通量保留每一阶界，在任意负时间闭区间上反复使用一阶增益，得到所有角向导数。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.OppositeHeat.HeatGainAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1128 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/OppositeHeat/HeatGainAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.OppositeHeat` 中 8 个声明，其中 7 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
