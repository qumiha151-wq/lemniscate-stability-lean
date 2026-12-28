# 角度比较所用的实际参数

[半径公式](../../../Research/PhaseHulls/ExplicitPhaseRadius.md) · [应力和周期](../../PhaseHullFlow/StressRange.lean) · [正则切片与能量](../../PhaseHullFlow/AngularData.lean)

下文的 $c,C$ 在 Lean 声明中写作 $d,M$。提取子列用的辅助常数可以更宽，代入半径公式时始终使用给定的 $c,C$。

- `Radius.period_bounds` 使用有界耗散切片上的绕数极限，将 $b c\sqrt c\le P\le b C\sqrt C$ 从实际曲线传到相位周期。
- `Radius.physical_band` 通过材料坐标中的应力恢复和重参数化，在几乎处处的物理时间得到 $c\le u^4\le C$。此处 $u^2=1/r$。`Radius.at_day` 用空间导数的强连续性把原界传到每个正则切片。
- `Radius.sharp.mass` 与 `Radius.sharp.angular` 分别证明 $\int u^2\le b C^2$ 和 $c^2\sqrt c\int|\xi_a|^2\le \mathcal D$，其中相位能量的导数为 $-3b\mathcal D$。
- `Radius.choose_day` 在同一条轨迹的 $(T/3,2T/3)$ 中选出一个正则时刻，满足 $\int|\xi_a|^2\le C^2/(c^2\sqrt c\,T)$。若处处超过此值，能量在该段的下降量就会严格超过上界。

这部分给出角度估计的起点。要用[投影宽度判据](../PhaseWidth/README.zh.md)，还需把短弧方向的控制传到接近初始时刻的切片。

## 复核

在 [PhaseHulls](../../lakefile.lean) 运行 `lake build PhaseHullFlow.AngularDataAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 394 个模块，未变动的依赖按哈希复用。[公理检查](../../PhaseHullFlow/AngularDataAudit.lean)覆盖本次导入的 `MigrationGeometry.PhaseHulls` 中 614 个声明，其中 465 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
