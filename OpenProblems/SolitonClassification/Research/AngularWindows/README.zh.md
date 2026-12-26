# 旋转项的投影和局部误差

[余项索引](../Remainders/README.zh.md) · [旋转项](../../SolitonClassification/Remainders/ProjectedForce.lean) · [区间误差](../../SolitonClassification/Remainders/AngularWindows.lean)

在单位生成元归一化下，旋转项本身只保证一阶小。投影到位置方向后，生成元实部与 1 的差是二阶量。投影到应力方向后，额外的一项由 `tilt` 的行列式估计控制，也是二阶量。`common` 对所有支撑点和方向统一选取常数。

`Fitted.proxy` 在应力模的平方根有线性下界的区间上，把相位校正转成慢时钟中的四个误差界。位置和应力各有一个端点误差与一个微分误差。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Remainders.AngularWindowsAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1600 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Remainders/AngularWindowsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Remainders` 中 544 个声明，其中 409 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
