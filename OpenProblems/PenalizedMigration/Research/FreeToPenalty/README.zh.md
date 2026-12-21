# 一条自由流与整段惩罚系数的等价性

[`Winding.free_iff`](../../PenalizedMigration/Carrier/FreeEquivalence.lean)对每个固定的 $B\ge0$ 和 $\Gamma\ge0$ 证明以下两个存在命题等价。

- 有一条光滑自由流，初始曲线 $X$ 嵌入，在某个正时刻的曲线 $Y$ 满足 $g_v(X,Y)> B L(X)$，其中 $v$ 是某个单位向量。
- 有一条光滑嵌入初始曲线 $U$、时刻 $T>0$ 和余量 $\delta>0$，对每个 $\gamma\in[0,\Gamma]$ 都存在从 $U$ 出发的光滑纯法向解。$U$ 完全在水平轴上方，所有解在 $T$ 时都完全在 $y=-(B L(U)+\delta)$ 下方。

反向只要取 $\gamma=0$。正向允许选取稍晚的起点并施行一次相同的相似变换。$U$ 可以依赖于 $B,\Gamma$，对整个系数区间固定。

## 保留任意初始参数化

[`free_stability`](../../PenalizedMigration/Carrier/FreePersistence.lean)从任意参数化的光滑自由流出发，允许切向速度。在任意内部闭区间 $[a,b]$ 上，足够小的实系数都有纯法向解，从原参数化的 $X(a)$ 出发，曲线像在整个区间上双向一致接近自由流。这个结论对所有转数成立，无需嵌入性。

证明先换成等速参数，再利用[等速稳定性](../GaugeStability/README.zh.md)。要恢复给定的初始参数，只需在时刻 $a$ 计算一次[归一化弧长](../../PenalizedMigration/Carrier/FixedLabels.lean)，将这个与时间无关的参数变换用于每个惩罚解的整段轨道。[法向速度方程](../../PenalizedMigration/Carrier/LabelTransport.lean)仍然成立。[距离比较](../../PenalizedMigration/Carrier/RestoreLabels.lean)只需要知道每个时刻的像集相同。

## 严格间隔与可选长度

若原流只给到闭区间 $[0,R]$，选取足够早的 $a>0$ 和足够晚的 $b<R$。[严格间隔和初始嵌入性](../../PenalizedMigration/Carrier/InteriorCrossing.lean)仍然成立，且长度和弯曲能的改变量可以任意小。[`from_free`](../../PenalizedMigration/Carrier/FromOneFreeFlow.lean)由此推出共同迁移。`length_range` 还给出常数 $D,\tau,\sigma>0$。对任意指定长度 $L>0$，可在系数区间 $[0,D/L^2]$ 取共同时间 $\tau L^4$ 和余量 $\sigma L$。

[`from_slices`](../../PenalizedMigration/Carrier/PenalizedFromSlices.lean)把这个结果接到自由流的初始逼近、正时刻正则性和终止图像估计上。当前仍需构造实现任意大 $B$ 的自由流。允许初始自交的原问题已有[单独的无条件证明](../../KernelReplay/Penalized.lean)。

## 接续证明

[整段系数的转数和长度](../PenalizedDegree/README.zh.md)对所有系数统一选择初始曲线的方向和遍历次数。

## 复核

在 [PenalizedMigration](../../) 运行 `lake build PenalizedMigration.Carrier.FreeToPenaltyAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 741 个模块，已有依赖按源码和编译对象的哈希核对后复用。[公理检查](../../PenalizedMigration/Carrier/FreeToPenaltyAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Winding` 中 281 个声明，其中 225 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
