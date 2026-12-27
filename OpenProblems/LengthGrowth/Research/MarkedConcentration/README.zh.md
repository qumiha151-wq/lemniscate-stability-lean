# 内部没有残余的力集中

[验收项 L2](../../../Completion.zh.md) · [原稿第五节](../LongChords/PhaseCoordinates.md) · [投影等式](../OptimalVelocity/README.zh.md) · [Lean 结论](../../LengthGrowth/LongChords/MarkedConcentration.lean)

`no_concentration` 处理随 $j$ 改变的任意 Borel 集 $B_j$，集合同时依赖钟时、物质坐标和 $(u,p,T)$ 三个标记。`tagged` 是从钟时与物质坐标到这五个量的映射。`markedIntegral` 将标记积分写成沿此映射的原像积分。

设 $\Lambda_j(B_j)\to 0$。对非负连续函数 $\chi$，只要它在内部时段外为零，就有

$$
\int_{B_j}\chi f_j^2\,d\Lambda_j \longrightarrow 0 .
$$

### 证明

1. [`Probe.complete`](../../LengthGrowth/LongChords/DualMinima.lean) 用一列固定的光滑空间测试，在每个正则时刻逼近投影代价。`Ceiling.meet` 在可测时间子集上取两种估计的较小值。迭代后，`Ceiling.small` 通过控制收敛把逐时刻的下确界转为时间积分估计。
2. [`Probe.error`](../../LengthGrowth/LongChords/ProbeError.lean) 对 $Q_j=h_1N_{j,1}+h_2N_{j,2}$ 记录带钟速权重的平方余项。用 $(f_j-Q_j)^2\le(1+\eta)f_j^2+(1+\eta^{-1})Q_j^2$ 控制测试功很负的时刻。`Probe.estimate` 将余项上界传至极限，仅用钟速乘以耗散的已有界。
3. `Event.compare` 用 $2(f_j-Q_j)^2+2\|Q_j\|_\infty^2$ 控制集合上的 $f_j^2$。先固定测试再让 $j$ 趋于无穷，第二项随集合质量消失。第一项由 [`interior_exact`](../../LengthGrowth/LongChords/OptimalVelocity.lean) 和可数测试的局部估计消去。

这条证明直接使用局部投影等式。任意连续带标记测试的平方误差极限单独核查。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.MarkedConcentrationAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 357 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/MarkedConcentrationAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 5169 个声明，其中 3728 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
