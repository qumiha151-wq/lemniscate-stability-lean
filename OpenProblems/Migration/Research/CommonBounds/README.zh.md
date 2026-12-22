# 从连续输入延拓到一般 $L^1$ 数据

[`Rate.common`](../../Migration/Carrier/Evolution/CommonBounds.lean) 和 [`Rate.entry_evolves`](../../Migration/Carrier/Evolution/EntrySolution.lean) 共同给出单个慢频率响应算子在两种时间空间里的含义和估计。

时间空间分别为 $C([a,b],\mathbb C)$ 和闭区间上按勒贝格测度定义的 $L^1$。其间的自然映射有[稠密像](../../Migration/Carrier/Evolution/TimeSpaces.lean)，[范数公式](../../Migration/Carrier/Evolution/PathNorm.lean)识别出实际的积分。用[上一步的估计](../FourthGain/README.zh.md)将积分算子延拓为 $L^1\to C$ 的有界线性映射。连续输入的值逐点与原积分解相同。

## 一般输入满足什么方程

令 $T_n$ 是核 $K_n$ 的时间积分算子，$R_n$ 使用终点速率乘核后的第 $n$ 个系数。对 $x\in L^1$，令 $y=T_nx$。Lean 证明对任意两个时刻 $s,t\in[a,b]$，

$$
y(t)-y(s)=\int_s^t\left(\mathbf 1_{n=0} x(u)-\nu(R_nx)(u)\right)\,du.
$$

[累积积分](../../Migration/Carrier/Evolution/Cumulative.lean)直接作用于等价类，无需在某个时刻给 $x$ 选取点值。这个[积分恒等式](../../Migration/Carrier/Evolution/IntegralPath.lean)可以逐项求和。[两种范数的估计](../../Migration/Carrier/Evolution/FullEstimates.lean)、端点取零和谱隙下的四阶增益全部保留。

这里的算子按单个频率差定义。

## 接续证明

[任意慢频率输入的演化方程](../SlowSuperposition/README.zh.md)给出任意加权可和输入的方程和端点值。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Evolution.CommonBoundsAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 130 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Evolution/CommonBoundsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Evolution` 中 288 个声明，其中 207 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
