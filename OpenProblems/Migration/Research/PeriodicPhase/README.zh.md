# 相位周期问题的非线性解

[`Auxiliary.small_data`](../../Migration/Carrier/WaveFlow/PeriodicPhase.lean) 对所有充分小的实振幅 $a$，用同一条解析分支构造[手稿](../Simple/Simple.tex)式 (4.4) 的解。原时间为 $r\le0$，空间周期为 $2\pi$。在 $r<0$ 有
$$
\begin{aligned}
 P_r &= -(1+2B)P_{\theta\theta},\\
 V_r &= \partial_\theta[(1+V)B_\theta],\\
 1+2B &= (1+V)^2/(1+P_\theta^2)^2 .
\end{aligned}
$$
`Cell` 记录方程、周期、无穷过去的衰减、密度扰动 $V$ 的零均值和终端条件
$$
 P(0,\theta)-\langle P(0)\rangle=a(\cos\theta-\cos(2\theta)).
$$
`terminal_mean` 把终端平均写成 $a^3$ 乘以高度强迫的有界线性泛函。

## 把两条方程一起求解

[`balance`](../../Migration/Carrier/WaveFlow/CoupledBranch.lean) 使用 $t=-r$ 与 $z=a^2$。把高度写成 $a$ 乘以热演化及其修正，把密度扰动写成 $z$ 乘以一个反向热方程的解。密度方程只把非线性通量作为未知量，外面的一次空间导数由反向解算子承担。这样右端只需要高度的两阶空间导数和归一化密度的一阶空间导数。

清去分母以后，先用密度通量的右端替换高度方程中的通量。`balance_iff` 证明替换前后解集相同，`balance_zero` 证明在 $z=0$ 时右端与两个未知量均无关。由此可用[同一个解析隐函数论证](../../Migration/Carrier/WaveFlow/AnalyticProfiles.lean)。`recover_speed` 与 `recover_flux` 恢复两个未清分母的等式。

这一结果针对快变量的固定周期问题。将振幅改为沿闭曲线变化的慢变量后，还要处理一阶修正和余项。

## 接续证明

[两段非线性周期图像的净增益](../PairedGraphs/README.zh.md)证明相位端的三次系数为六分之一，并给出两段周期解的严格分离。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WaveFlow.PeriodicPhaseAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 34 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WaveFlow/PeriodicPhaseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WaveFlow` 中 611 个声明，其中 489 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
