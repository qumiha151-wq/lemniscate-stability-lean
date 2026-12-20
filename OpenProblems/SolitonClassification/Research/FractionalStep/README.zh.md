# 用闭合条件读出分数波位移

自交计数要比较相隔若干圈、相位相差一部分波长的两段曲线。本页证明这一比较的离散引理。它只用返回映射的一阶导数，允许返回时扣除公共的转角。

## 结论

记每次返回后的状态为 $x_{n,i}$，固定 $d\ge1$。设各状态趋于同一个点，放大后的相邻差由同一个线性映射 $A$ 传递。假定 $A-I$ 在每个向量上迭代有限次后得到零，并且 $Av=v$。如果

$$c_n(x_{n,d}-x_{n,0})\longrightarrow r v,$$

那么

$$c_n(x_{n,1}-x_{n,0})\longrightarrow (r/d)v.$$

- [`fractional`](../../SolitonClassification/Cycles/FractionalTurn.lean) 给出带一般映射的版本。
- [`shifted_fraction`](../../SolitonClassification/Cycles/FractionalEndpoint.lean) 允许波数和参数同时变化，从初始点的收敛推出其余各点的收敛。

## 证明

把相邻差相加，[总位移的线性部分](../../SolitonClassification/Cycles/TelescopingSheets.lean)是 $I+A+\cdots+A^{d-1}$。它在固定方向上乘以 $d$。[核为零](../../SolitonClassification/Cycles/UnipotentTransport.lean)由对 $A-I$ 的迭代次数归纳得到。

还需要排除相邻差放大后无界的可能。[`Carries.pull`](../../SolitonClassification/Cycles/InverseTransport.lean) 同时缩放待求向量与常数 1，利用紧性和单射性恢复原尺度。[`from_endpoint`](../../SolitonClassification/Cycles/EndpointTransport.lean) 对变化的波数直接在连续函数空间中取割线极限。

这个引理只确定一阶相对位移。相反相位的相切情形还要计算二阶误差。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Cycles.FractionalStepAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1428 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Cycles/FractionalStepAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete` 中 43 个声明，其中 32 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
