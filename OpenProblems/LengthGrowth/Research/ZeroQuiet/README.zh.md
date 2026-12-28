# 高应力区间的方向控制

[原稿第 5 节，式（15）](../LongChords/PhaseThroughZeros.md) · [峰值判别](../../LengthGrowth/LongChords/ZeroPeak.lean) · [反演与方向](../../LengthGrowth/LongChords/ZeroCone.lean) · [梯度差](../../LengthGrowth/LongChords/ZeroQuiet.lean)

在长度至多 $8r$ 的区间 $I$ 上，记 $A=\max_I\sqrt S$，$D_I=\int_I \sqrt S\,|W_y|^2$。`Cap.Fiber.mag_gap` 直接估计 $S^2$ 的振幅。若 $A^5>262144rD_I$，`Cap.Fiber.cone` 将应力方向与模长同时限制在窄锥内。这里的数值只是证明所用的上界。

`Cap.Fiber.Cone.inv_diff` 通过平面反演的距离公式控制位置导数。`Cap.Fiber.cone_gap` 对两条弦的速率之间的整段使用二阶导数界。`Cap.Fiber.quiet` 给出梯度差平方乘 $S^{3/2}$ 后的上界，量级为 $rD_I$。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroQuietAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 431 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroQuietAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 1773 个声明，其中 1366 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
