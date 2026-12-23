# 从对数厚度导数到时间导数

[`Clock.composition`、`Run.rem_bound`、`Run.rem_variation` 和 `Run.rem_jet`](../../Migration/Carrier/TimeSynthesis/CompositionBounds.lean) 把沿厚度参数的估计转成实际时间上的估计。记 $g(t)=\log d(t)$，设 $F$ 在厚度对数所在区间上的前 $J$ 阶导数及函数值均由 $H$ 控制。令 $J\ge1$。若对 $1\le i\le J$，$g^{(i)}$ 的上确界和绝对积分均至多为 $C S^i$，其中 $C\ge1$，则
$$
 \|\partial_t^i (F\circ g)\|_\infty,\quad
 \|\partial_t^i (F\circ g)\|_1
 \ \le\ H(2^J C S)^i .
$$

## 保留一阶的小常数

设 $l$ 是两端共同的极限，且 $\int |g-l|$ 与 $\int |g'|$ 都至多为 $V$。则 $F(g(t))-F(l)$ 本身及其一阶导数的绝对积分均至多为 $HV$。因此一阶不必支付速度尺度 $S$。

证明从 $(F\circ g)'=g'\,(F'\circ g)$ 开始。每次展开乘积都把一个正阶的 $g$ 导数留在积分里，另一个因子用低阶上确界控制。所需光滑性只在实际参数区间逐点使用。

## 接续证明

[时间变换的两种频移估计](../ShiftKernelDecay/README.zh.md)在实际厚度曲线上验证公式（3.2），并用可积核和常数项逐点还原。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TimeSynthesis.CompositionBoundsAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 14 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TimeSynthesis/CompositionBoundsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TimeSynthesis` 中 79 个声明，其中 47 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
