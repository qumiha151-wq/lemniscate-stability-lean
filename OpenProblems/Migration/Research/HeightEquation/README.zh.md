# 从频谱到第一行方程

[`spatial`、`height_jet`、`smooth_part` 和 `height_equation`](../../Migration/Carrier/LowHeight/HeightEquation.lean) 证明逆变换后的函数具有所需的两次空间导数和一次时间导数。空间方向用可积上界交换求导与积分。时间方向用 `μ² = 1 + |ξ|` 吸收频率因子。

二阶导数的正则分量减去 `(ω + 1)Y` 后仍满足一阶权重估计。把两部分合起来，得到精确的低频方程 `(∂t + 3/2)y + y″ − 2dr = G`。本步中的 `r` 取自约化解。

## 接续证明

[低频余项的衰减](../SmallRemainders/README.zh.md)控制全部对数导数，合成时变厚度下的余项，并量化通量衰减。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.LowHeight.HeightEquationAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 181 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/LowHeight/HeightEquationAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.LowHeight` 中 241 个声明，其中 174 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
