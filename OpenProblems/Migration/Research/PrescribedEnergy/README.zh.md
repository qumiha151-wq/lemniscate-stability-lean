# 指定初始总长度、转数与能量下限

[主定理](../../Migration/Carrier/InitialEnergy/PrescribedEnergy.lean) · [初始能量公式](../EnergySequence/README.zh.md) · [自由迁移](../FreeMigration/README.zh.md)

[`oriented`](../../Migration/Carrier/InitialEnergy/PrescribedEnergy.lean) 给定任意初始长度 $L>0$、方向 $n=\pm 1$、间隔下限 $R$ 和能量下限 $H$。可以使初始曲线整条在水平轴上方，初始弯曲能量大于 $H$，并在某时刻整条移到 $-\max(R,0)$ 以下。初始一段正长度的时间内曲线保持嵌入。

## 振荡次数与覆盖次数分别怎样影响能量

[`all_lengths`](../../Migration/Carrier/InitialEnergy/PrescribedEnergy.lean) 固定非零整数转数 $n$ 与目标间隔比 $B\ge 0$，给出一列与初始长度无关的数 $K_N$。对充分大的振荡次数 $N$，每个正长度 $L$ 都能由一条光滑自由迁移解实现，间隔大于 $BL$，且

$$
E(0)L=K_N,\qquad
\frac{K_N}{N^2}\longrightarrow C\ge n^2(2\pi)^2 b\,\mathrm{stress}>0 .
$$

[`place_signed`](../../Migration/Carrier/InitialEnergy/PrescribedEnergy.lean) 先把单圈曲线放到所需的半平面，缩放到长度 $L/|n|$，再选定方向并走 $|n|$ 圈。缩放保持能量长度积，遍历则把它乘以 $n^2$。末态和初态的有向间隔不会因重复遍历而改变，故预先将单圈目标提高到 $B|n|$ 即可。

$|n|>1$ 时初始参数曲线有重复覆盖。上式给出可实现的一列能量值，未声称每个指定能量都能实现。

[正惩罚的对应结果](../../../PenalizedMigration/Research/PenaltyEnergy/README.zh.md)按系数区间给出可选的初始长度范围。

## 接续证明

[自然方向和嵌入时间](../NaturalFamily/README.zh.md)给出自然方向和保持嵌入的时间下界，并计算实际观察时间的首项修正。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.InitialEnergy.PrescribedEnergyAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1620 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/InitialEnergy/PrescribedEnergyAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.InitialEnergy` 中 50 个声明，其中 48 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
