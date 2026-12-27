# 相位坐标有平坦区间时的曲线

[验收项 L2](../../../Completion.zh.md) · [原稿式 (9)–(10)](../LongChords/PhaseCoordinates.md) · [公共时刻](../PhaseChannels/README.zh.md)

在物理时间内部，取前面构造的相位原函数 $A$。由于 $n\ge0$ 且一个周期积分为 $P>0$，$A$ 是到实线的连续单调满射，允许有平坦区间。

1. [`reparametrize`](../../LengthGrowth/LongChords/PhaseFibres.lean) 由 $n=\sqrt{m|X_y|}$ 与已有的上下界得到 $|X_y|\le K n$。积分后，若两点相位相同，位置也相同。因此 $\widetilde X(A(y,s),s)=X(y,s)$ 唯一确定一条闭合的 $P$ 周期曲线，并给出统一的空间 Lipschitz 界。
2. [`phase_time`](../../LengthGrowth/LongChords/PhaseDescent.lean) 在固定空间点上证明时间连续性。先用一小段空间平均和统一空间 Lipschitz 界把相位原函数的平方积分连续性转成逐点连续性，再用前一步的距离估计。这也给出联合连续性。
3. [`Gauge.pull_total` 和 `pull_difference`](../../LengthGrowth/LongChords/PhasePullback.lean) 对非严格单调的 $A$ 证明周期换元和两个时刻之间的恒等式。令 $\Psi'=\phi$，$A_i=A(\cdot,s_i)$。对一个位置分量有
   $$
     \int_0^P \phi(\widetilde X_2-\widetilde X_1)\,da
     =\int_0^1 \phi(A_1)n_1(X_2-X_1)\,dy
        -\int_0^1 (X_2)_y(\Psi(A_2)-\Psi(A_1))\,dy .
   $$
   右端使用原坐标，两项均无需对逆映射求导。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.PhasePullbackAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 339 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/PhasePullbackAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 4686 个声明，其中 3396 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
