# 停钟区间和全时钟上的支撑值

[原稿第 5、6 节](../../../Research/PhaseHulls/StrictPhaseHulls.md) · [Lean 证明](../../PhaseHullFlow/StoppedSupport.lean)

记 $\tau$ 为极限物理时间，$a$ 为最后一个零时刻，$b$ 为第一个达到终止时间的时刻。对任一固定单位方向，记投影最大值为 $h(s)$。

| 时钟位置 | 支撑值 | Lean 声明 |
| --- | --- | --- |
| $s\le a$ | $h(a)\le h(s)$ | `Detector.initial` |
| $s\le a$ 且初始 $\epsilon I$ 沿子列趋于零 | $h(a)=h(s)$ | `Detector.initial_eq` |
| $s\ge b$ | $h(b)=h(s)$ | `Detector.terminal` |

[两个积分的估计](../SupportTests/README.zh.md)直接给出上述三条凸包结论。物理时间差为零时，先令频率趋于无穷，再令估计中的 $r$ 趋于无穷，能量检验不能增加。反向比较时，若较晚的曲线严格低于一个高度，较早的能量检验由分支积分估计控制。在末端，`Detector.calm_of_active` 提供从左逼近 $b$ 的低代价切片。每个切片可以用自己的子列。先固定 $r$ 传到 $b$，再令 $r$ 趋于无穷，避免对末端瞬时力作假设。

结合[主时段严格增长](../PhaseTraces/README.zh.md)，`Detector.common_support` 给出全时钟的下界 $h(a)$。`Detector.strict_support` 证明在 $\tau(s)<\tau(t)$ 且第一时刻满足 $\tau(s)>0$ 或小初始力条件时，$h(s)<h(t)$。这里的结论针对极限支撑函数，有限频率下的统一裕量还要经过紧性论证。

## 复核

在 [PhaseHulls](../../lakefile.lean) 运行 `lake build PhaseHullFlow.StoppedSupportAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 387 个模块，未变动的依赖按哈希复用。[公理检查](../../PhaseHullFlow/StoppedSupportAudit.lean)覆盖本次导入的 `MigrationGeometry.PhaseHulls` 中 514 个声明，其中 392 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
