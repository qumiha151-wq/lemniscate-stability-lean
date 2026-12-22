# 非零初值的一阶稳定性

[`uniform_trace`](../../Migration/Carrier/TraceSpace/LowTraceStability.lean) 证明非线性向量方程的稳定性。只要求初值的一阶傅里叶误差小，五阶傅里叶范数可以任意大。

## 结论

固定有限时间窗 $[0,S]$、光滑正的主系数和背景上界 $K\ge1$。采用[同一解算子的两类线性估计](../StrongInverse/README.zh.md)。存在 $L\ge2$ 和 $D,\eta>0$，对所有正整数周期倍数 $N$ 及子区间 $[a,b]\subseteq[0,S]$ 均成立。

设 $Z$ 是背景导数数据，$V$ 为背景速度，$Z$ 各分量和斜率倒数有四阶傅里叶上界 $K$，且其主系数等于给定系数的取样。取 $0<A\le\eta$，假设

* 初始位置差 $\varphi$ 的一阶傅里叶范数至多为 $A$，五阶傅里叶范数有限。
* 背景的向量残差 $A_1(\operatorname{original}(V,Z))\le A$。

那么存在 $R\ge1$ 和修正 $u$，在起点逐点满足 $u(a)=\varphi$，更新后的斜率处处非零，时间内部精确满足原向量方程，并有

$$
A_1(u)\le DA,\qquad
\max\{ I_1(\partial_x^i u), A_1(\partial_x^i u)/R\}
 \le L^{i-4}DA,\quad 0\le i\le4.
$$

$R$ 可以依赖初始五阶范数，$L,D,\eta$ 均先于该范数选定。特别是位置和一阶导数的上确界误差不含 $R$。一阶傅里叶小量是对各频率绝对求和的要求，这里没有断言任意 $C^1$ 小扰动都满足它。

## 证明顺序

1. [`cooling_integral`](../../Migration/Carrier/TraceSpace/HomogeneousLift.lean) 对初始频率 $\xi$ 乘 $e^{-(L^4+\xi^4)(t-a)}$。直接积分给出四阶增益。
2. [`seed_exists` 和 `seed_residual`](../../Migration/Carrier/TraceSpace/LiftedData.lean) 选取 $R$，把延拓加入背景并估计新残差。
3. [`trace_compresses` 和 `fixed_solution`](../../Migration/Carrier/TraceSpace/TraceSolution.lean) 在差值中消去共同延拓和指数因子，应用[临界估计](../CriticalBound/README.zh.md)构造精确解。
4. `choose_scale` 取 $\delta=1/L$，再以背景、时间窗和线性常数决定小量门槛。

这是向量方程的定理。宏观应用还需核对参考运动、初值重标度和单周期末态的傅里叶小量。

## 接续证明

[第一段末态的宏观初值](../TraceHandoff/README.zh.md)保留绝对位置，给出小斜率初值的精确重标度和单周期衰减的充分条件。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TraceSpace.LowTraceStabilityAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 801 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TraceSpace/LowTraceStabilityAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TraceSpace` 中 417 个声明，其中 296 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
