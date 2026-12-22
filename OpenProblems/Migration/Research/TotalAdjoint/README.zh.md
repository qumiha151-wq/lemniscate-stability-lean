# 从逐个频率到整个余项算子

[`Law.complete_remainder`](../../Migration/Carrier/Macro/ApproximationMatrix.lean) 将第 9 节的余项 $K$ 组装成有界线性算子，并证明它在算子范数下可用有限秩算子逼近。这里的空间是两个分量所有空间频率上的连续路径，范数为各路径一致范数之和。Lean 用 [`DataSum`](../../Migration/Carrier/Macro/AbsoluteData.lean) 表示这个巴拿赫空间。

## 高频尾部为何消失

[一阶增益](../TrialEquation/README.zh.md)给出

$$
(1+|m_j|)\sum_i\|K_{ij}\|\le C .
$$

固定输入列 $j$，所有输出行的和绝对收敛。每一项都可由[有限时间采样](../KernelApproximation/README.zh.md)逼近，故整列也可逼近。再取有限个输入频率，遗漏部分的算子范数至多是[被舍弃各列范数的上确界](../../Migration/Carrier/Macro/FiniteInput.lean)。由上式，该界趋于零。

## 泛函的快速衰减从哪里来

若连续线性泛函 $W$ 在 $I-K$ 的值域上为零，就有 $W=WK$。[`forms_decay`](../../Migration/Carrier/Macro/TotalAdjoint.lean) 将这一等式限制到单列，再反复使用一阶增益，得到 $\|W_j\|$ 的任意阶多项式衰减。这个结论可以接到[具体二阶系统的伴随唯一性](../AdjointControl/README.zh.md)上。

## 接续证明

[连续时间输入的精确自由端点右逆](../ContinuousInverse/README.zh.md)将频率估计和两类自由端点测试接到实际方程。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Macro.TotalAdjointAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 361 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Macro/TotalAdjointAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Macro` 中 645 个声明，其中 469 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
