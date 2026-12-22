# 变系数四阶方程的统一右逆

[`variable_inverse`](../../Migration/Carrier/Damped/VariableInverse.lean) 给出光滑正双周期系数 $\alpha$ 的解算子。令 $\alpha_N(t,x)=\alpha(t,x/N,x)$。固定时间上界和傅里叶阶数 $j$，可统一选定 $d>0,B\ge0,R\ge1$。对所有 $L\ge R$、所有正整数周期参数 $N$ 和任意时间子区间 $[a,b]$，求解

$$
u_t+dL^4u+\alpha_N\partial_x^4u=f,\qquad u(a)=0.
$$

解在每个时刻四次连续可微，方程在时间内部逐点成立。对 $0\le i\le4$，

$$
\|\partial_x^i u\|_j\le B L^{i-4}\|f\|_j.
$$

同一估计适用于两个输出之差和对应的输入之差。`comparison_inverse` 直接应用于冻结曲线的主系数 $|z_0|^{-4}$。

## 为什么只需有限次修正

除以 $d$，令 $c=1-\alpha_N/d$。记 [常系数解算子](../ConstantInverse/README.zh.md) 为 $T$，$Q=\partial_x^4 T$。从 $P_0=0$ 开始递推

$$
P_{k+1} f=T f+cP_k(Q f).
$$

1. [`Multiplier.charge_bound`](../../Migration/Carrier/Damped/ProductEstimates.lean) 证明乘积求导中只要一个导数落到系数上，就多出 $1/L$。时间导数项也满足这个估计。
2. [`Stage.law_step`](../../Migration/Carrier/Damped/ParametrixStep.lean) 用原方程抵消最高阶项。剩下的主误差是 $c^kQ^k f$，其余项至多为 $C_k\|f\|_j/L$。
3. 由[统一幂次估计](../PrincipalMultiplier/README.zh.md)选取 $k$ 使 $\|c^k\|_j\le 1/4$。因为 $\|Q\|\le1$，再选 $L\ge4C_k$ 即可使总误差至多为一半。[`exact_forcing` 和 `forcing_difference`](../../Migration/Carrier/Damped/ContractingResidual.lean) 求出修正后的右端项并控制差值。

这里解决了带阻尼的线性问题。后续还需控制曲线的非线性余项和初始数据。

## 接续证明

[四阶项与低阶项的差值估计](../NonlinearDifference/README.zh.md)单独控制四阶项的系数差，并给出包括长度项的加权估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Damped.VariableInverseAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 776 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Damped/VariableInverseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Damped` 中 276 个声明，其中 186 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
