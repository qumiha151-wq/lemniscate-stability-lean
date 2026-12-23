# 依赖输入频率的乘子怎样合成

[`Dominated.plane`、`Dominated.exact_sum` 和 `Family.representation`](../../Migration/Carrier/TimeSynthesis/ExactSuperposition.lean) 允许不同输入频率拥有不同的时间核。记 $\eta$ 为输入频率，$\zeta$ 为额外频移。设在固定角度上
$$
 F(\eta,t)=U(\eta)+\frac{1}{2\pi}\int e^{it\zeta}T(\eta,\zeta)\,d\zeta .
$$

## 一个真正的输出密度

若 $T$ 联合连续且有乘积型可积上界，则可交换两次积分。把 $\xi=\eta+\zeta$ 作为输出频率，输出密度为
$$
 V(\xi)=U(\xi)+\frac1{2\pi}\int T(\eta,\xi-\eta)\,d\eta .
$$
使用[频移矩界](../WeightedShift/README.zh.md)和可积的输入权重后，Lean 证明 $V$ 连续、绝对可积，且
$$
 \frac1{2\pi}\int e^{it\xi}V(\xi)\,d\xi
  =\frac1{2\pi}\int e^{it\eta}F(\eta,t)\,d\eta .
$$
两边的归一化相同。推导同时保留常数项与变化项，逐个时刻成立。

## 接续证明

[时间频率权重与高频误差](../TransferEstimates/README.zh.md)证明正负频率权重的合成界，以及高度与质量两项的频移积分增益。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TimeSynthesis.ExactSuperpositionAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 159 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TimeSynthesis/ExactSuperpositionAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TimeSynthesis` 中 302 个声明，其中 186 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
