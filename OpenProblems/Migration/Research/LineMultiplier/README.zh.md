# 从两个空间变量回到长周期曲线

[`line_estimate`](../../Migration/Carrier/LongPeriod/LowerOrders.lean) 和 [`line_multiplier`](../../Migration/Carrier/LongPeriod/LineMultiplier.lean) 是第 10 节中把冻结解放回长周期曲线的第一步。

对正整数 $N$ 和整数 $r$，取 $\xi=r/N$。沿 $a=x/N,\ y=x$ 代入，并乘上 $e^{i\xi x}$。原来的模式 $e^{ima+ily}$ 成为物理频率 $q/N$，其中 $q=r+m+Nl$。不同的 $(m,l)$ 可能对应同一 $q$。把这些项全部收集起来，

$$
(\mathcal F_{N,r}u)_q=\sum_l u_{q-r-Nl,l}.
$$

## 重合的频率怎样处理

[`reindex`](../../Migration/Carrier/LongPeriod/FoldingIndex.lean) 保留一个快指标，将 $(m,l)$ 一一对应到 $(q,l)$。固定 $q$ 求和时用三角不等式。若 $|\xi|\le 1$，则

$$
\sum_q (1+|q/N|)^j \|(\mathcal F_{N,r}u)_q\|
\le 2^j\sum_{m,l}(1+|m|)^j(1+|l|)^j\|u_{ml}\| .
$$

这个估计适用于任意巴拿赫空间系数，无须假设慢变量有有限频带。[积分形式的演化方程](../../Migration/Carrier/LongPeriod/LinePaths.lean)和慢变量上的卷积均可与此求和交换。

## 为什么单独处理一个余数类

把该类输入 $f_l$ 放在慢频率 $m=0$ 上，就可以用[冻结逆](../FrozenInverse/README.zh.md)估计任意阶慢频率权重。[`lift_bound` 和 `coset_at`](../../Migration/Carrier/LongPeriod/InputRow.lean) 验证输入范数保持不变，并且在 $q=r+Nl$ 处准确还原 $f_l$。这为直接估计物理微分与冻结微分的差提供了条件。

## 接续证明

[平移相位与实际微分的误差](../PhysicalError/README.zh.md)证明无须截断慢频率即可得到与周期成反比的误差。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.LongPeriod.LineMultiplierAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 210 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/LongPeriod/LineMultiplierAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.LongPeriod` 中 53 个声明，其中 44 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
