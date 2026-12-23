# 低频差估计的幂次余量

[`lower_band` 和 `on_band`](../../Migration/Carrier/MovingDensity/LowBand.lean) 把[厚度比较](../ThicknessComparison/README.zh.md)放回第 3 节所用的频率窗口。保持两组数据的频率、$P$ 和 $dcG+J$ 一致，数据界为 $K$。

## 实际幂次

当两种厚度均至多为 $n^{-0.77}$，且 $|\xi|\le B n^{0.74}$，对每个固定的 $C>0$、非负整数 $p$ 和 $B\ge0$，充分大的 $n$ 满足
$$
 C(1+\log n)^p |H_2-H_1|\le n^{-0.76}K,\qquad
 C(1+\log n)^p |I_2-I_1|\le n^{-0.02}K.
$$
这里 $H=Mb+2dc z$。窗口允许固定倍数的扩大，并已计入 $\mu^2=1+|\xi|$ 的常数项。

## 一般形式

若最大厚度至多 $n^{-\alpha}$，其中 $\alpha>0$，且 $|\xi|\le Bn^\gamma$，则任取 $\beta<\alpha$，上面两个右端可分别换为 $n^{-\beta}K$ 和 $n^{\gamma-\beta}K$。因此只要 $\gamma<\beta<\alpha$，就同时获得衰减。该结论是单频估计，时间合成还需要控制乘子和时间导数。

## 接续证明

[厚度与频率无关的公共定义域](../FixedDomain/README.zh.md)证明周期、反射、转弯商与空间导数关系构成闭子空间。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MovingDensity.LowBandAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 138 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MovingDensity/LowBandAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MovingDensity` 中 58 个声明，其中 41 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
