# 两套逆算子在实际厚度下的七个输出

[`Lines.swept`](../../Migration/Carrier/TimeSynthesis/FieldSynthesis.lean) 将[空间逆算子](../NormalizedSymbol/README.zh.md)和[时变频谱的合成定理](../JointSynthesis/README.zh.md)接起来。输入为五个数据的连续频谱，在每个输入频率满足 `Split.Five`，振幅为 $K E_k(\eta)$。厚度满足 `Parameters.Control`，取 $k\ge1$、$J\ge k+48$，并满足 `Thin` 的小厚度条件。

## 同时适用的两套解

- 完整解按照厚度组装全部数据，保留 $G$ 和 $P$。
- 约化解去掉 $G$，在组装数据时把 $R$ 换成 $|\sin q|$。求逆仍使用实际的正厚度。

对每套解，令 $\mu=\sqrt{1+|\eta|}$，$R=|\sin q|+d$，$W=1+\mu R$。七个输出分别是

$$
 \mu y,\quad z,\quad R z'/W,\quad R b,\quad I/W,\quad
 (\mu^{-1}+d)b(0),\quad R^2 r/W .
$$

每个输出都有对频率与角度联合连续的频谱，模长至多为同一个常数乘 $E_k$。其逆变换逐时刻等于把当时的厚度代入对应空间解后对输入频率作积分的结果。这里的 $\mu$ 始终取输入频率，时间变化可以改变输出频率。

## 连续性的来源

`Thin.on_radius` 利用算子范数下的光滑性。`Lines.full_state` 和 `Lines.low_state` 把它作用到连续数据上。最后，`observe_joint` 在有界连续函数空间中同时改变函数和求值点，从而保留角度的连续性。

## 接续证明

[高频的高度与完整质量](../HighOutputs/README.zh.md)在真实五项输入上证明高度、完整质量的频谱界和两项频移矩界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TimeSynthesis.FieldSynthesisAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 162 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TimeSynthesis/FieldSynthesisAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TimeSynthesis` 中 418 个声明，其中 274 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
