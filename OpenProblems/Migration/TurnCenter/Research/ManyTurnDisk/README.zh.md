# 多圈曲线的共同圆盘

[总表](../../README.zh.md) · [原稿](../../../Research/TurnCenter/TurnWidthDisk.md) · [主定理](../../TurnCenterFlow/ManyTurnDisk.lean)

对光滑的闭合浸入自由弹性流，记 $n$ 为带符号转数，$B=\int k^2\,ds$，$d=LB-(2\pi n)^2$。两个范围都由 `Motion.many_turn_disk` 覆盖。

| 绝对转数 | 初始余量上限 |
| --- | --- |
| $\lvert n\rvert\ge2$ | $4\lvert n\rvert$ |
| $\lvert n\rvert\ge81$ | $8\pi+12\sqrt{1+16n^2}$ |

设 $C=(2\pi n)^{-1}\int X k\,ds$，$R=2\pi|n|/B$，$\beta=(23/20)\sqrt{d(0)}/(2\pi|n|)$。任意 $0\le s\le t$ 都满足
$$
 \overline B(C(s),\beta R(s)+R(t)/100)\subseteq\operatorname{conv}X(t).
$$
因此 $C(0)$ 是所有时刻凸包的公共内点。`Motion.disk_of_width` 也给出原稿式 (1) 中未限定整数阈值的判据。

## 从实际曲线到估计

1. [宽度与角度](../../TurnCenterFlow/ManyTurnSupport.lean)　沿闭曲线上连接两点的两段弧分别积分，得到投影之差至多为总变差的一半。再对投影切向和法向的乘积求导，控制垂直方向的支撑距离。负曲率的贡献用平方项估计。
2. [时间求导](../../TurnCenterFlow/CenterVariation.lean)　曲率加权位置的一阶变化中，两次分部积分合成一个周期边界项。证明在正时间求导，并单独证明连续性直到初始时刻。
3. [坐标变换与位移](../../TurnCenterFlow/CenterDrift.lean)　把实际流的积分化成同一条曲线的弧长积分，应用[速度估计](../SignedMobility/README.zh.md)，在位移方向上积分。
4. [余量与圆盘](../../TurnCenterFlow/ManyTurnDisk.lean)　用[已有的能量单调性](../../../../LengthGrowth/LengthGrowth/ActualFlow/NashPower.lean)保持初始阈值。定理输入包括 `ForwardImmersion`、纯法向流方程、转角和初始余量。无需另行假定宽度、矩或速度条件。

## 复核

在 [TurnCenter](../../lakefile.lean) 运行 `lake build TurnCenterFlow.ManyTurnDiskAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 191 个模块，未变动的依赖按哈希复用。[公理检查](../../TurnCenterFlow/ManyTurnDiskAudit.lean)覆盖本次导入的 `MigrationGeometry.Flow.TurnCenter.Actual` 中 277 个声明，其中 216 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
