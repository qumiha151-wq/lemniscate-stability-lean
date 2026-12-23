# 低频两个误差的全阶估计

[`Split.Five.low_errors` 和 `low_band_errors`](../../Migration/Carrier/MovingDensity/LowSymbolBounds.lean) 把[低频恒等式](../ReducedPair/README.zh.md)中的厚度因子保留到每一阶。记 $L$ 为原逆估计，$N$ 为五个数据的范数界。以 $E_H$ 表示质量误差中暂不含新斜率 $2dcZ$ 的部分，以 $E_J$ 表示通量行引入的数据改变。对 $D=d\,\partial_d$，得到
$$
 |D^j E_H|\le 5dLN\, j!(16L+2)^j,\qquad
 |D^j E_J|\le 4\mu^2 dLN\, j!(16L+2)^j .
$$

## 允许厚度任意靠近零

若 $0<d\le e\le1/2$ 且 $j+1\le1+\log(3/e)$，则
$$
 d L(d)^{j+1}\le e L(e)^{j+1}.
$$
证明把对数之差写成 $\log(e/d)$，再用 $1+x\le e^x$。因此每个固定阶数的估计只需要厚度上限。

## 原稿中的频带

设 $d\le n^{-0.77}$、$|\Im\omega|\le B n^{0.74}$，其中 $B$ 固定。对每个固定求导阶数以及任意固定的常数和对数幂，乘上这些因子后的两个误差最终分别至多为 $n^{-0.76}N$、$n^{-0.02}N$。这里控制的是合成前的符号。关于实际时间的导数还涉及厚度曲线的导数。

## 接续证明

[从厚度导数到时间导数](../CompositionBounds/README.zh.md)从参数估计推出时间导数的上确界与绝对积分界，同时保留一阶的较小代价。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MovingDensity.LowSymbolBoundsAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 149 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MovingDensity/LowSymbolBoundsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MovingDensity` 中 652 个声明，其中 441 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
