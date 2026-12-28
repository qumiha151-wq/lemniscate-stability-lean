# 有限频率下的严格包含

[原稿（1）、（3）](../../../Research/PhaseHulls/StrictPhaseHulls.md) · [Lean 主定理](../../PhaseHullFlow/StrictHulls.lean) · [凸包与半径的定义](../../PhaseHullFlow/HullCriterion.lean)

`Disk.strict_hulls` 从原曲线出发。`Flow T K M` 自带正时间长度、正尺度、正上界、自由流方程和两项上界。`Disk.Slab p c` 补充闭区间光滑性、长度和应力的下界。这里 $M$ 是原稿的 $C$。提取子列时才将用于紧性估计的下界减到 $\min(c,1)$。

固定 $\delta>0$。存在只依赖 $c,M,T,\delta$ 的 $K_0,r,\eta>0$，使得 $K\ge K_0$ 且 $0\le s<s+\delta\le t\le T$ 时，以下任一条件足以推出
$$
H(s)+\overline B(0,rK)\subseteq H(t).
$$

- $s\ge\delta$。
- 初始的 $\int |k_{ss}+k^3/2|\,ds\le\eta K^4$。
- 初始的 $\int (k_{ss}+k^3/2)^2\,ds\le(\eta^2/M)K^7$。

`Disk.initial_identity` 核对原弧长积分与时钟代价的尺度。`Disk.squared_suffices` 在同一条初始曲线上用平方积分推出绝对值积分的条件。`Disk.finite_gap` 先用 L1、L2 抽取共同子列，再用[全时钟的不等式](../HullPassage/README.zh.md)排除反例序列。主定理的假设里无需给出极限轨迹、定向支撑差或瞬时力的一致上界。

这一项完成原稿（3）。[共同圆盘（2）及显式半径](../CommonDisk/README.zh.md)另由 `Radius.common_disk` 给出，包含初端宽度的验证。

## 复核

在 [PhaseHulls](../../lakefile.lean) 运行 `lake build PhaseHullFlow.StrictHullsAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 390 个模块，未变动的依赖按哈希复用。[公理检查](../../PhaseHullFlow/StrictHullsAudit.lean)覆盖本次导入的 `MigrationGeometry.PhaseHulls` 中 562 个声明，其中 427 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
