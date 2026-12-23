# 高频质量项与固定上半径

[`mass_exact`、`Split.Fits.mass_fixed` 和 `high_gain_with_logs`](../../Migration/Carrier/MovingDensity/FullMassBounds.lean) 保留通量方程中的完整质量
$$
 H=Mb+2d\cos(q)z+P,\qquad I_q=\omega H .
$$
这里 $P$ 也随厚度改变。由[归一化解估计](../NormalizedSymbol/README.zh.md)，对输入范数界 $N$，$H/R$ 的各阶界是 $4LN\,j!(16L+18)^j$。用固定上半径 $R_+=|\sin q|+D$，$D\ge d$，则 $H/R_+$ 的界可取 $4LN\,j!(16L+2)^j$。

## 高频部分还剩多少幂次

在 $n^{-1.01}\le d\le n^{-0.77}$ 时取 $D=n^{-0.77}$。从固定半径换回真实半径所用的乘子 $R_+/R$，其第 $j$ 阶对数导数至多为 $j!16^j n^{0.24}$。在 $|\xi|\ge n^{0.74}$ 时，
$$
 \frac{n^{0.48}n^{0.24}}{1+|\xi|}\le n^{-0.02}.
$$
因此任意固定的常数和对数幂乘上左端后，最终都小于等于 $n^{-0.01}$。这一步验证了符号估计和幂次预算。沿实际时间曲线产生的频移仍需傅里叶积分估计。

## 接续证明

[低频只需已有的周期逆](../ReducedPair/README.zh.md)从同一个正厚度逆提取基准质量和通量，并给出替换高度后的精确误差。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MovingDensity.FullMassBoundsAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 146 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MovingDensity/FullMassBoundsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MovingDensity` 中 577 个声明，其中 385 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
