# 从相位曲线的短弧到共同圆盘

[原半径公式](../../../Research/PhaseHulls/ExplicitPhaseRadius.md) · [三角形](../../PhaseHullFlow/DiameterDisk.lean) · [投影与初端](../../PhaseHullFlow/PhaseWidth.lean)

`Disk.short_turn` 表示间距不超过 $2h$ 时，两个单位方向之差的平方范数至多为一。若在接近初始时刻的正则切片上有这个估计，且相位速度下界为 $r>0$，则

1. `Disk.phase_width` 证明每个方向的投影宽度至少为 $hr$。取一个切向平行于该方向的点，选取符号后，在包含它、长度为 $2h$ 的区间上投影导数至少为 $r/2$。
2. `Disk.first_trace` 把正则切片上的下界传到初始停钟区间的末端。此处只用物理时间内部的切片和位置连续性。
3. `Disk.triangle` 在直径两端之外选取距直径所在直线至少 $hr/2$ 的第三点。`Disk.inradius` 把有向面积写成三个顶点到同一支撑线的距离的线性组合，系数绝对值均不超过直径。因此重心到每条支撑线的距离至少为 $hr/6$。
4. `Disk.phase_disk` 结合全时钟支撑比较和一致收敛，在充分大的子列上得到半径 $Khr/12$ 的共同圆盘。

此处的短弧估计仍是前提。取 $r=1/\sqrt C$ 时几何步骤保留原稿半径中的系数。

## 复核

在 [PhaseHulls](../../lakefile.lean) 运行 `lake build PhaseHullFlow.PhaseWidthAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 392 个模块，未变动的依赖按哈希复用。[公理检查](../../PhaseHullFlow/PhaseWidthAudit.lean)覆盖本次导入的 `MigrationGeometry.PhaseHulls` 中 591 个声明，其中 448 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
