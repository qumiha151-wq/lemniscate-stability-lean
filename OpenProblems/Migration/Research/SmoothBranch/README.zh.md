# 从单个收敛展开得到任意阶正则性

[`Branch.data_smooth`](../../Migration/Carrier/Departure/SmoothBranch.lean) 证明，同一个[满足严格阈值条件的古解](../SubcriticalExit/README.zh.md)可以在开带 $|a|<1/2$ 上写成关于 $(a,x)$ 联合光滑的六元组。物理振幅参数取 $r=a^2$，零振幅也在证明范围内。构造解时的代数权阶 $j$ 可以固定，包括 $j=0$。

## 如何提升正则性

1. [`Strip.Coeff.derivatives`](../../Migration/Carrier/Departure/StripSeries.lean) 对平方参数的幂级数逐项求导。固定任意振幅导数阶 $i$，幂的导数由一个只依赖 $i$ 的常数控制，因此这些导数与已有的空间求导相交换。
2. [`Strip.Layers.gain`](../../Migration/Carrier/Departure/AmplitudeCalculus.lean) 利用两个连续偏导数提高联合正则性。`Strip.Layers.map` 用一阶链式法则归纳处理任意光滑复合。
3. [`Branch.lower_channels` 与 `Branch.time_gain`](../../Migration/Carrier/Departure/BranchRegularity.lean) 先提高位移及前三个空间导数的正则性。时间分量等于 $(\lambda/2)a\,\partial_a v$，同步提高。
4. `top_order` 从实际几何方程中分离 $v_{xxxx}$。若 $z$ 表示驻波标架下的切向量，这一项的系数为 $\operatorname{Re}z/|z|^2$。由 $|z-1|\le1/18$，它严格为正。`Branch.recovery_gain` 用其余五个分量光滑地恢复第四阶导数。

`Branch.all_orders` 重复这一步，始终使用原来的解和同一个开带。这就免去了为每个新阶数重新做收缩估计的过程。

## 接续证明

[单周期古解的任意阶指数衰减](../AncientDecay/README.zh.md)对任意两阶数给出混合导数的指数衰减，保留线性速率。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Departure.SmoothBranchAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 714 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Departure/SmoothBranchAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Departure` 中 623 个声明，其中 464 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
