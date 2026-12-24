# 一次共轭对称化即可得到实解

[`moving_real_inverse`、`real_solution` 和 `real_values`](../../Migration/Carrier/MovingSolver/RealRightInverse.lean) 给出实值情形。对复数解的每个频谱分量作同一个变换

$$
U(\xi,q)\longmapsto\frac{U(\xi,q)+\overline{U(-\xi,q)}}{2}.
$$

所有归一化权重关于频率均为偶函数。这个投影的范数至多为一，重复投影不改变结果，反演值恰为原函数的实部。`real_records` 与 `real_equation` 验证实部保留全部空间关系和三个方程的导数关系。

所得算子对实数线性，满足与复数右逆相同的对数幂上界。任意输入得到的是右端实部的解。若三行右端均为实值，解就满足原方程。

## 接续证明

[慢质量输入的直接构造](../ShiftedMass/README.zh.md)先控制移位时间导数，再构造常数密度和周期通量。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MovingSolver.RealRightInverseAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 189 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MovingSolver/RealRightInverseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MovingSolver` 中 79 个声明，其中 67 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
