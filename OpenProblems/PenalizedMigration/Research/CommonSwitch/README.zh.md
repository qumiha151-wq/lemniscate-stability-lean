# 同一条运动的所有有向遍历

[`Switch.family`](../../PenalizedMigration/Carrier/CommonSwitch.lean) 从[自由流的一次切换条件](../../../Migration/Research/SingleSwitch/README.zh.md)推出下面的统一结论。这里不需要额外假设惩罚流存在或连续依赖。自由流一侧仍须构造满足切换条件的实例。

## 哪些数据可以共享

固定相对间隔 $B\ge 0$。存在 $D,\tau,\sigma>0$ 和常数 $K$，对每个 $L>0$，可以选定一条光滑的嵌入初始曲线 $U$，满足
$$
 \operatorname{length}(U)=L,\qquad E(U)L=K.
$$
取 $T=L^4\tau$。对每个 $\gamma\in[0,D/L^2]$，选一条初值为 $U$ 的运动 $F$。它在 $T$ 时从横轴上方完全到达下方，绝对间隔严格大于 $(B+\sigma)L$。

`Shared` 的量词顺序保证以下两种选择互不依赖。

* 针对转数 $n\ne0$ 选择有向遍历次数 $m(n)$，满足 $|m(n)|=|n|$。这个选择对整段惩罚系数相同。
* 针对系数 $\gamma$ 选择运动 $F$。对所有 $n\ne0$，直接取 $F(t,m(n)x)$，这仍是同一系数下的解，在整个时间段上转数为 $n$，保持原绝对间隔。

多重遍历的总长度和能量均乘以 $|n|$，按总长度计算的间隔下界变为 $(B+\sigma)/|n|$。初始参数曲线嵌入当且仅当 $|n|=1$。

## 如果预先指定转数

把自由流的目标比值改成 $B|n|$ 即可补偿多重遍历。`Switch.free_degree` 允许任意正总长度。`Switch.penalty_degree` 对每个固定的有界非负系数区间，允许所有充分小的正总长度。这里没有推出固定正惩罚系数下任意初始长度都可行。

## 应用

[有界系数区间的迁移定理](../EmbeddedPenalty/README.zh.md)从自由流解析构造得到这里的切换条件。

## 复核

在 [PenalizedMigration](../../) 运行 `lake build PenalizedMigration.Carrier.CommonSwitchAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1465 个模块，已有依赖按源码和编译对象的哈希核对后复用。[公理检查](../../PenalizedMigration/Carrier/CommonSwitchAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.NormalFlow` 中 108 个声明，其中 69 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
