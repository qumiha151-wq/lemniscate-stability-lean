# 时间正则性与三个方向的求导

[`Time.Regular`](../../Migration/Carrier/WaveFlow/TemporalClosure.lean) 以递推方式描述时间正则性。零阶要求有[带权空间估计](../DecayingTerms/README.zh.md)。提高一阶，要求存在一个低一阶的函数，等于原函数在 $r<0$ 的时间导数。`Evolves.closed` 证明同一个函数在 $r=0$ 给出左导数。

## 三个方向

[`Basic.has_partial`](../../Migration/Carrier/WaveFlow/MixedAlgebra.lean) 对快变量 $\theta$、慢变量 $q$ 和波数倒数 $h$ 分别给出真实偏导数及其带权表示。有限次重复后，常数可以改变，但 $|\lambda|e^{r/2}$ 因子不变。

`Evolves.commute` 利用[导数交换引理](../../Migration/Carrier/WaveFlow/ExchangePartial.lean)把这三个方向的导数与时间导数交换。由此 `Regular.diff` 证明每个空间或参数偏导数都保留原有的时间正则阶数。

## 一次泰勒多项式

令 $L F=F(0)+h\,\partial_h F(0)$，括号中的零指 $h=0$。`Evolves.linear` 证明
$$
 \partial_r (L F)=L(\partial_r F).
$$
`Regular.linear`、`Regular.mul` 和 `Regular.invSq` 验证取一次泰勒多项式、相乘和取 $(1+F^2)^{-1}-1$ 保留时间正则性。下一步是把针对实际波列的时间方程写成这些运算的组合。

## 接续证明

[任意阶时间导数下的二阶余项](../TemporalTaylor/README.zh.md)在闭负半轴上证明任意给定阶时间导数的二阶余项界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WaveFlow.TemporalClosureAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 57 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WaveFlow/TemporalClosureAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WaveFlow` 中 1392 个声明，其中 1021 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
