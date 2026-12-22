# 傅里叶积分方程与时空点值方程

[`motion_iff`](../../Migration/Carrier/MovingFrame/TimeDerivative.lean) 证明两种时间演化条件等价。令 $a\le b$，$p$ 是非负整数。设 $u$ 的傅里叶系数按 $(1+|n|)^p$ 加权后，时间一致范数之和有限。右端 $g$ 只要求零阶同类条件。两者的每个系数都是闭区间上的连续路径。以下两条条件等价。

* 对每一分量和频率，任意两时刻间 $\widehat u$ 的增量等于 $\widehat g$ 的积分。
* 对每个空间点，在开时间区间上有 $\partial_t u=g$。

[`val_joint` 和 `val_cf`](../../Migration/Carrier/MovingFrame/FrameSamples.lean) 从绝对收敛级数还原函数，同时给出联合连续性与重取傅里叶系数的公式。[`val_x` 和 `val_ext`](../../Migration/Carrier/MovingFrame/FrameDifferentiation.lean) 允许逐项求空间导数到第 $p$ 阶，并从点值相等推出系数相等。

时间方向先使用[积分形式](../../Migration/Carrier/MovingFrame/PhysicalTime.lean)，由闭区间上的连续性恢复两端的增量。这样在时变基底中对两个分量应用乘积法则时，无须延拓解或额外指定端点导数。

这一步适用于连续时间输入。只有时间 $L^1$ 正则性时，仍使用积分形式。

## 接续证明

[时变矩阵的乘积法则与傅里叶乘子估计](../MatrixTimeDeriv/README.zh.md)把矩阵卷积和点值乘法对应起来，并证明空间、时间乘积法则。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MovingFrame.VectorReadoutAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 388 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MovingFrame/VectorReadoutAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MovingFrame` 中 60 个声明，其中 51 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
