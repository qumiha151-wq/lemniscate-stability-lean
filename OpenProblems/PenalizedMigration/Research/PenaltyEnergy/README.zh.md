# 带长度惩罚时同时指定间隔比和能量下限

[正惩罚定理](../../PenalizedMigration/Carrier/PenaltyEnergy.lean) · [共同初值与光滑流的定义](../../PenalizedMigration/Carrier/EmbeddedPenalty.lean) · [自由流中的能量极限](../../../Migration/Research/EnergySequence/README.zh.md)

## 给定惩罚区间

[`short_high`](../../PenalizedMigration/Carrier/PenaltyEnergy.lean) 固定方向 $n=\pm1$、间隔比 $B\ge0$、惩罚区间 $[0,\Gamma]$ 和任意实数 $H$。存在 $\rho>0$，对每个 $0<L\le\rho$，可以选择一条初始简单闭曲线 $U$、一个时刻 $T>0$ 和余量 $a>0$。初值同时满足

$$
L(U)=L,\qquad E(U)L>H .
$$

每个 $\gamma\in[0,\Gamma]$ 对应一条从 $U$ 出发的光滑流。初态在水平轴上方，时刻 $T$ 整条曲线在 $-(BL+a)$ 以下。初始嵌入区间可以随 $\gamma$ 改变。这里使用能量与长度的乘积，单独缩小一条固定曲线不能提高这个乘积。

## 振荡次数与允许的长度

[`quadratic`](../../PenalizedMigration/Carrier/PenaltyEnergy.lean) 对所有非零转数 $n$ 给出一列能量长度积 $K_N$，满足

$$
K_N/N^2\longrightarrow C\ge n^2(2\pi)^2 b\,\mathrm{stress}>0 .
$$

对充分大的 $N$，可选正数 $D_N,\tau_N,\sigma_N$。给定 $L>0$，整段 $0\le\gamma\le D_N/L^2$ 的流共用初值、观察时间 $L^4\tau_N$ 和间隔余量 $L\sigma_N$。转数绝对值大于一时使用多重覆盖。这里没有断言 $D_N$ 有独立于 $N$ 的正下界。

[`retune`](../../PenalizedMigration/Carrier/PenaltyEnergy.lean) 先固定自由迁移解，再用乘法的连续性选择重启精度，把能量长度积的误差压到 $1/(N+1)$ 以下。即使能量增长，重启仍保留首项系数。最后取足够大的 $N$ 使 $K_N>H$，取 $\rho=\sqrt{D_N/(\Gamma+1)}$ 即得到共同的长度范围。

## 复核

在 [PenalizedMigration](../../) 运行 `lake build PenalizedMigration.Carrier.PenaltyEnergyAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1779 个模块，未变动的依赖按哈希复用。[公理检查](../../PenalizedMigration/Carrier/PenaltyEnergyAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.AnalyticPenalty` 中 12 个声明，其中 11 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
