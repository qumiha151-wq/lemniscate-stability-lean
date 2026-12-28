# 角度逼近与实际方向的识别

[原稿第 3 节](../../../Research/PhaseHulls/StrictPhaseHulls.md) · [扩散系数](../../PhaseHullFlow/DiffusionControl.lean) · [误差总量](../../PhaseHullFlow/DiffusionBudget.lean) · [时间步的传递](../../PhaseHullFlow/AngularApproximation.lean)

`Angular.Relative.Track.approx` 的输入是物理时间的弱方程、既有的正则性和环带界，以及一组在足够细的隐式步下保持的角度条件。若较晚时刻 $t$ 的角度与实际方向完全一致，则在较早正则时刻 $s$，对每个 $\epsilon>0$，存在仍满足这些条件的角度 $g$，使
$$
\int r(s)\big(1+2(g-F)^2\big)\big(1-\xi(s)\cdot(\cos g,\sin g)\big)<\epsilon.
$$

证明有两层时间细分。

1. 先固定大数 $K$。在 $D\le 2K$ 的正则时刻，空间导数控制与切向的时间连续性给出扩散系数的一致模。每个短时间段内，选取一个这样的时刻，固定其系数。若该段没有这样的时刻，取端点的系数即可。其余时刻的误差由 $(D-K)_+$ 的积分控制。`Relative.excess_small` 用控制收敛证明该积分趋于零。
2. 在系数固定的段内，`Relative.Track.block` 先给当前角度的能量乘上一个足够小的正常数，保持严格的总误差界，再作更细的隐式步。段末可舍去这个非负能量项。下一段重新选择乘数，因而不需要跨段的角度导数上界。

两层细分都只取正则端点。此处使用比较角度对实际方向的逼近，足以传递原稿的空间振幅估计。

## 复核

在 [PhaseHulls](../../lakefile.lean) 运行 `lake build PhaseHullFlow.AngularApproximationAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 416 个模块，未变动的依赖按哈希复用。[公理检查](../../PhaseHullFlow/AngularApproximationAudit.lean)覆盖本次导入的 `MigrationGeometry.PhaseHulls` 中 1288 个声明，其中 937 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
