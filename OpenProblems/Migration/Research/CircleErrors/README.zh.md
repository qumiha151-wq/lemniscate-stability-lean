# 整圈波列的两条物理误差界

[`Family.all_angles`](../../Migration/Carrier/Pulse/CircleErrors.lean) 验证对每个 $j\ge0$，存在 $C_j>0$，使同一个小振幅区间、所有 $n\ge2$、$r\le0$ 和 $q\in\mathbb R$ 都满足
$$
 |\partial_r^j E(r,q)|\le C_j|\lambda|n^{-1} e^{r/2},\qquad
 |\partial_r^j P(r,q)|\le C_j|\lambda|n^{-2} e^{r/2}.
$$
这里 $E,P$ 是将式（4.6）的整圈物理量代入 $t=r/n^2$ 后的函数，切换点用左导数。

## 证明中的两个区域

在支撑内，`height_error_eq` 用 $\phi'(q)^2=1$ 和余切项的反射公式核对高度残差。`rate_integrable` 验证整圈真实通量的角导数在过去绝对可积。`mass_error_eq` 将密度积分还原为[内部波列的积分](../AllTimeOrders/README.zh.md)。两个误差都不带额外符号。

在支撑外，`absent_errors` 从[所有角度上的函数定义](../CircleSymmetry/README.zh.md)推出两项恒为零。用导数的局部性便得到同样的任意阶估计。结论在转弯点也有效，但仍只涉及内部波列在整圈上的延拓，尚未加入使曲线正则的奇高度。

## 接续证明

[切换时刻的整圈展开与正平均增益](../SwitchMean/README.zh.md)把各阶空间估计和切换公式接到整圈，并验证慢项的正平均值。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Pulse.CircleErrorsAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 67 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Pulse/CircleErrorsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Pulse` 中 168 个声明，其中 117 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
