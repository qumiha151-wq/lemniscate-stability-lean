# 第一段末态的宏观初值

[`linked_transfer`](../../Migration/Carrier/Macroscopic/TraceHandoff.lean) 将[第一段比较](../FirstComparison/README.zh.md)的真实末态变成[非零初值稳定性](../LowTraceStability/README.zh.md)可接受的输入。

设 $\gamma$ 是慢相位末态，$b$ 是单周期的平均前进速度。在已有长轨道和相容的单周期向前解上，假设波纹的快速方向导数满足 `Relaxation`，即能在某个共同时间使该导数的零阶傅里叶绝对和对所有正整数 $N$ 同时任意小。则给定 $\varepsilon>0$，可先选 $t>0$ 和惩罚上界 $\eta>0$，再取充分大的 $N$。对每个 $|\kappa|\le\eta$ 都有从原末态精确出发的第一段运动 $Y_N$，使

$$
\varphi_N(x)=\frac{Y_N(t,Nx)}{Nb}-\gamma(x),\qquad
A_1(\varphi_N)\le\varepsilon,\quad A_5(\varphi_N)<\infty .
$$

五阶范数不要求对 $N$ 一致有界。整个重标度保留绝对位置。

## 三项误差

[`placement_identity` 和 `placement_bound`](../../Migration/Carrier/Macroscopic/AbsolutePlacement.lean) 分出实际修正、单周期波纹和初始偏移。若快速方向导数的上界为 $M$，则三项合计至多

$$
2M/b+K/N+(H/b)|\kappa|.
$$

[`restore`](../../Migration/Carrier/Macroscopic/RescaledTrace.lean) 用绝对位置界控制平均值，非零频率用导数控制。正是这一步允许带着慢变平移进入第二段。

## 一个充分条件

[`straightened_transfer`](../../Migration/Carrier/Macroscopic/TraceHandoff.lean) 证明，如果 $t(\partial_xZ(t,x)-b)$ 可写成 $U(1/t,x)$，且 $U$ 在倒数时间为零处也光滑并满足周期条件，则局部时钟随慢位置变化时仍有 $M\le C/t$。这个充分条件只涉及单周期运动。

本组尚未从单周期初值证明向前解存在和上述衰减。仅有切向量一致收敛还不足以直接调用这里的傅里叶估计。

## 接续证明

[第二段比较的精确演化](../SecondComparison/README.zh.md)给出从该初值出发的真实运动，阈值与五阶初始范数的大小无关。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Macroscopic.TraceHandoffAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 804 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Macroscopic/TraceHandoffAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Macroscopic` 中 58 个声明，其中 41 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
