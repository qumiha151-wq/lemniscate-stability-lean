# 保留一次时间矩的线性乘法

[`Channel`、`pass` 和 `multiply`](../../Migration/Carrier/LowHeight/LinearMultipliers.lean) 把逐个输入的估计提升到整个复线性输入空间。`Channel` 同时记录频谱上界、空间对称性和复线性。`pass` 对依赖厚度的解析族做时间合成，`multiply` 则给出乘以时变偶系数后的频谱和严格的时域恒等式。

各项估计保留分母中的 `1 + |ξ|/cutoff N`。这使后续质量修正可以直接在频谱上取一次时间导数。

## 接续证明

[低频约化解的重建](../LowCoordinates/README.zh.md)从五类截断输入推出频谱上界和逐点重建公式。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.LowHeight.LinearMultipliersAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 178 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/LowHeight/LinearMultipliersAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.LowHeight` 中 149 个声明，其中 108 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
