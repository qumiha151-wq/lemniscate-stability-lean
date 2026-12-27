# 公共时钟的速度极限和可测选取

[原稿第 2、3 节](../LongChords/MacroscopicPhase.md) · [移动时刻的应力](../MovingStress/README.zh.md) · [Lean 证明](../../LengthGrowth/LongChords/ActiveTimes.lean)

## 物理时间在哪里前进

记 $p_j$ 为有限频率下从公共时钟回到物理时间的映射，$\tau$ 为一致极限。速度 $\alpha_j=\Delta_j/(1+d_j)$ 在 $[0,1]$ 上连续，且
$$
 0\le\alpha_j\le T+M^2,\qquad
 \int_0^x\alpha_j(s)\,ds=p_j(x).
$$
[`Clocks.weak_square`](../../LengthGrowth/LongChords/ClockTests.lean) 从区间积分收敛得到所有平方可积测试下的收敛，使用区间指标函数张成的稠密子空间和统一范数界。`Clocks.weak_star` 通过截断和 $L^1$ 逼近给出
$$
 \int_0^1 f\alpha_j\longrightarrow\int_0^1 f\tau',\qquad f\in L^1(0,1).
$$
定义 $A=\{s:\limsup_j\alpha_j(s)>0\}$。用 $A$ 的补集的指标函数作测试，`Clocks.supported` 证明 $\tau'>0$ 的时刻几乎处处属于 $A$。这里仅得到该方向的包含关系。

## 如何选取可测的极限

[`Weighted.Observes`](../../LengthGrowth/LongChords/WeightedSelection.lean) 表述所需条件。观测值 $Z_j$ 一致有界，并且在每个固定时刻，只要子列的速度有统一正下界，其观测值就收敛到同一个 $V$。对速度和观测值的可测性作显式假设。

对 $s\in A$，在每个指标 $n$ 之后找第一个速度超过上极限一半的指标，得到可测选取。把 $V$ 在 $A$ 外置零得到可测的 `readAt`。若速度趋零，一致界直接控制加权项；否则加权项偏离零会强制存在一条速度下界为正的反例子列。`Observes.integral` 用支配收敛得到
$$
 \int \alpha_j\,\operatorname{dist}(Z_j,\mathrm{readAt})^2\to0.
$$
这个积分引理对有限测度成立。应用于应力时，距离选为一个闭空间周期上的一致距离。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ActiveTimesAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 224 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ActiveTimesAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 1753 个声明，其中 1242 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
