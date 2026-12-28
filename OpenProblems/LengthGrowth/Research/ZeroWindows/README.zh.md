# 回返估计的积分形式

[原稿第 5 节的式（17）、（18）](../LongChords/PhaseThroughZeros.md) · [弦的两个端点](../../LengthGrowth/LongChords/ZeroReturn.lean) · [局部估计](../../LengthGrowth/LongChords/ZeroWindowBound.lean) · [滑动区间](../../LengthGrowth/LongChords/ZeroWindows.lean)

`Cap.Fiber.by_both` 把梯度差的平方分给弦的两个端点。每份同时受差值和单个梯度控制。`Cap.Fiber.window` 在以另一端 $z$ 为中心的区间内分别用方向控制和回返积分，两种情形得到同一个上界 $C r^2 D_{[z-4r,z+4r]}$。

`Cap.Fiber.reverse` 利用周期平移和 Fubini 定理把积分中心换回当前点。`Cap.slide_avg` 计算滑动区间内的能量积分，`Cap.Fiber.windows` 得到总费用至多 $8 C r^3 D_{\mathbb T}$。这里的 $C$ 只依赖应力上界和固定的两个平滑参数。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroWindowsAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 434 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroWindowsAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 1825 个声明，其中 1409 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
