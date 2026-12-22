# 原法向误差的统一估计

[`reference_normal`](../../Migration/Carrier/Comparison/GeometricError.lean) 证明原法向误差 $e=X_t\cdot N+F(X)$ 在任意固定阶的加权傅里叶范数中都是 $O(N^{-1})$。`Prepared.normal` 还适用于四次连续可微、五个输入满足同一比较条件的修正曲线。

## 速度因子

[`Tracks.magnitude_bound`](../../Migration/Carrier/Comparison/AbsoluteSpeed.lean) 处理从[除以速度的误差](../VectorDefect/README.zh.md)到原误差时出现的模长。令 $z_0$ 为冻结切向量，$f=|z/z_0|^2$。在半径至多 $1/2$ 的球中解

$$
u=((f-1)-u^2)/2.
$$

这给出 $(1+u)^2=f$。由于 $1+u$ 实部严格为正，只能取正根，因此 $|z/z_0|-1$ 也保持原误差阶。

## 手稿所需的空间估计

`reference_holder` 证明每个固定的有限时间段都有一个常数 $C$。对充分大的周期参数 $N$，同时有

$$
|e(t,x)|\le C/N,\qquad
|e(t,y)-e(t,x)|\le (C/N)|y-x|^\alpha,\qquad 0<\alpha\le1.
$$

短距离用一阶导数上界，长距离用函数值上界。这一步验证参考运动的误差条件。要把参考运动换成精确流，仍需稳定性论证。

## 接续证明

[从真实末态保留两组斜率](../LinkedHistories/README.zh.md)在保留几何结论的同时，给出慢修正与整个位置差的傅里叶斜率估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Comparison.GeometricErrorAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 762 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Comparison/GeometricErrorAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Comparison` 中 264 个声明，其中 191 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
