# 偶热解远离转弯处的宽度增益

[`Off.local_all`](../../Migration/Carrier/EvenHeat/EvenOffTurns.lean) 在[全局估计](../EvenGlobalSpectrum/README.zh.md)之外再得到一个角宽因子。设 $P=2K+4$，若实际余弦系数满足
$$
 (1+\rho\omega_i)^{P+j}|\Delta^j a_i|\le A\rho^{j+1},\qquad 0\le j\le4,
$$
则对 $N\rho\ge1$ 及满足 $|G(q)|\le B(2|\sin q|)^4$ 的连续函数，$G U,G U_q,G U_{qq}$ 的时间包络常数都至多为 $C_{J,K} A\rho B$。这包括支撑远离转弯的任意固定连续截断。

[`DifferenceDecay.jet` 与 `Off.jet`](../../Migration/Carrier/EvenHeat/EvenDifferenceBounds.lean) 先把宽度估计与[热乘子差分](../HeatSymbolDifferences/README.zh.md)合并。对空间阶数 $a$，第 $m$ 阶相邻差分给出频率幂 $\omega_i^{a-m}$。取 $m\ge a+2$，余下的 $\omega_i^{-2}$ 可和。`Off.cancellation` 通过[无穷级数的分部求和](../AngularSummation/README.zh.md)保留初始的低频项。

该定理给出从系数差分到局部估计的推导，具体端部抬升函数仍需验证这些系数界。

## 接续证明

[缩放初值的系数差分](../LocalizedCoefficient/README.zh.md)在固定区间完成伸缩和傅里叶积分，给出任意阶系数差分与平均值的共同估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.EvenHeat.EvenOffTurnsAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 31 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/EvenHeat/EvenOffTurnsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.EvenHeat` 中 229 个声明，其中 185 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
