# 从五个输入到向量误差

对每个固定时间上界和傅里叶阶数，`reference_defect` 给出长周期参考曲线的两个估计，

$$
\|R_g(X_N)\|\le C_j/N,\qquad
\|\operatorname{Im}\operatorname{rate}(X_N)\|\le C_j/N.
$$

第二项是原法向误差除以参数速度。常数对所选时间段的所有子区间统一。

## 推导

[`rate_tracks`](../../Migration/Carrier/Comparison/RationalRate.lean) 把复数的实部和虚部用共轭表示，把主系数 $|z|^{-4}$ 写成 $(z^{-1}\overline{z^{-1}})^2$。这样只需控制一个倒数。用[已验证的运算规则](../TrackingAlgebra/README.zh.md)即可原样代入曲率三次式。

[`Prepared.vector` 和 `Prepared.scalar`](../../Migration/Carrier/Comparison/VectorDefect.lean) 从真实输入与冻结输入的五个差值出发，用冻结方程精确消掉主项。`Prepared.immersed` 给出速度正下界，`Prepared.leading` 控制四阶主系数的差。

`Prepared.change` 允许再加入大小为 $O(1/N)$ 的导数或速度修正。这个表述保留处理空间变化的末态位置修正的余地。这里尚未由参考曲线构造后续的精确流。

## 接续证明

[原法向误差的统一估计](../GeometricError/README.zh.md)恢复真实速度因子，给出同时适用于 $0<\alpha\le 1$ 的误差界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Comparison.VectorDefectAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 760 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Comparison/VectorDefectAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Comparison` 中 244 个声明，其中 175 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
