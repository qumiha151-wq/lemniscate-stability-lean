# 连续频谱的完备空间

[`Signal`、`Profile.pack` 和 `readout_inj`](../../Migration/Carrier/SpectralData/FrequencySpace.lean) 为[高频方程](../HighSystem/README.zh.md)的误差迭代准备带权空间。

## 权重和反射

给定连续且严格为正的权重 $X(\xi)$。把连续频谱 $U(\xi,q)$ 除以 $X(\xi)$，得到有界连续函数。要求在角度上有周期 $2\pi$，并满足 $U(\xi,\pi-q)=\sigma U(\xi,q)$。这些等式定义了上确界范数下的闭线性子空间，因此所得空间完备。

`Profile.pack` 把逐点给出的 $|U|\le K X$ 转成范数至多 $K$ 的元素。`readout_profile` 恢复逐点估计，`readout_inj` 保证表示唯一。适用的权重包括 $E_k$、$\mu^\ell E_k$ 与 $\mu^{-\ell} E_k$。这里采用连续频谱，能直接在每个频率求值。

## 重新送入空间逆算子

`section_norm` 在一个完整周期上使用紧致性，证明频率和角度联合连续就能推出频率到空间函数的一致范数连续。`data_norm` 对三个方程的数据同时应用这个结论。

## 接续证明

[五项输入与连续的频率分解](../FiveInputs/README.zh.md)构造完整的五分量输入，验证反射符号、振幅约束和高低频的互补分解。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.SpectralData.FrequencySpaceAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 169 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/SpectralData/FrequencySpaceAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.SpectralData` 中 44 个声明，其中 27 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
