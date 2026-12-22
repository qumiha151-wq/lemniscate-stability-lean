# 傅里叶误差的四则运算

[`Contracts.solve`](../../Migration/Carrier/Comparison/WienerInverse.lean) 直接对物理空间的函数求不动点。假设半径为 $M$ 的球上差值缩小至少一半，零点的像不超过 $M/2$。证明把问题移至完备的加权傅里叶系数空间，再用系数唯一性把解送回原函数。

## 处理分母

设 $f$ 有倒数且 $\|f^{-1}\|\le K$，$\|g-f\|\le\delta$。这里的范数对每个傅里叶系数先取时间上确界，再加权求和。若 $K\delta\le 1/2$，则 `cap_perturb` 证明 $g$ 可逆并有 $\|g^{-1}\|\le 2K$。对于同一邻域内的两个函数，`nearby_inverses` 给出

$$
\|u^{-1}-v^{-1}\|\le 4K^2\|u-v\|.
$$

## 处理周期趋于无穷的情形

[`Tracks`](../../Migration/Carrier/Comparison/TrackingAlgebra.lean) 要求两个函数族一致有界，差值不超过 $C/N$，同一估计适用于固定时间段的所有子区间。`Approximates.tracks` 从[参考曲线导数的展开](../ReferenceJets/README.zh.md)得到这个性质。加、减、乘、取幂、共轭都保持它。`Tracks.inverse` 只需验证冻结函数非零、冻结倒数一致有界，即可把这个性质传给两个倒数。

## 接续证明

[从五个输入到向量误差](../VectorDefect/README.zh.md)证明向量误差和除以速度的法向误差在任意固定阶数下都是 $O(1/N)$。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Comparison.TrackingAlgebraAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 758 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Comparison/TrackingAlgebraAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Comparison` 中 209 个声明，其中 151 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
