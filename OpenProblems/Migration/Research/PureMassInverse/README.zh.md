# 只依赖移位时间导数的质量估计

[`rate_lift`、`completed` 和 `pure_inverse`](../../Migration/Carrier/SlowSource/PureMassInverse.lean) 给出一个不依赖具体热方程的求解结论。假设 `F` 为实值，`U` 反演为 `F`，且 `(1/2 + iξ)U` 属于偶对称的零阶输入空间，范数至多为 `K`。则三行方程在右端 `(0,0,F)` 下有实解，完整解范数至多为 `C(1 + log N)^j K`。

直接构造的状态只有四个非零输出坐标。将其多余的通量和质量送入精确右逆，逐项抵消后再作实投影。估计不含最小厚度的倒数。

## 接续证明

[热斜率平方的固定解](../SquarePreparation/README.zh.md)验证热斜率平方、移位导数和固定实解的统一衰减估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.SlowSource.PureMassInverseAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 191 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/SlowSource/PureMassInverseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.SlowSource` 中 91 个声明，其中 61 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
