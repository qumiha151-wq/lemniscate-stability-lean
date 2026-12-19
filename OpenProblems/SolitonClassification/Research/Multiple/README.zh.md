# 圆形极限附近的多次振荡周期

[周期定理](../../SolitonClassification/Limits/MultiplePeriod.lean) · [两条轨道的差](../../SolitonClassification/Limits/GapEquation.lean) · [线性化矩阵](../../SolitonClassification/Limits/CircleJacobian.lean) · [核验记录](verification.json)

考虑[相位方程](../PhaseField/README.zh.md)，记相位时间为 $x$，快速相位为 $\phi=rx+\phi_0$，四次振子的周期为 $P$。一次振荡在 $x$ 中占据的时间是 $s=P/r$。

## 结论与条件

设 $r_n\to\infty$，轨道 $Z_n=(X_n,Y_n,w_n,a_n,b_n)$ 在整条实轴上一致趋近同一个圆形平衡点

$$
Z_*=(0,q,1,1,0),\qquad q^2=3\gamma.
$$

选取任意正整数 $k_n$，使 $k_ns_n$ 是轨道的周期。假设 $k_ns_n\to L$，且 $s_n$ 本身不是周期。则

$$
L>0,\qquad \omega L=j\pi,\qquad j\in\{1,2,\ldots\}.
$$

[`short_is_single`](../../SolitonClassification/Limits/MultiplePeriod.lean)给出了方便应用的形式。若 $\omega L<\pi$，则从某项起，一次振荡后就已重复。这里没有要求 $k_n$ 是最小的重复次数。上述结论也没有假设轨道偏离平衡点的幅度有统一正下界。

## 直接比较实际轨道

1. **归一化相邻振荡之差。** 设 $d_n(x)=Z_n(x+s_n)-Z_n(x)$。它在一个周期上的最大范数 $M_n$ 为正。对于每个 $x$，把 $k_n$ 次相邻差相加会首尾抵消。故在同一个周期内，$d_n/M_n$ 至少有两个取值相距不小于 $1$。见[循环求和](../../SolitonClassification/Limits/CyclicSpread.lean)和[移动区间上的极限](../../SolitonClassification/Limits/MovingSpread.lean)。
2. **让小误差在相除后仍然小。** 相邻振荡具有完全相同的快速相位数据。把[精确平均方程](../PhaseField/README.zh.md)在两条轨道上相减。周期原函数与余项对状态的[一致 Lipschitz 估计](../../SolitonClassification/Limits/UniformInputs.lean)给出差为 $O(M_n)$，乘回小参数再除以 $M_n$ 后趋于零。
3. **得到非恒定的周期线性解。** [`limit_equation`](../../SolitonClassification/Limits/GapEquation.lean)适用于具有同一相位的任意两条轨道，只要它们一致趋近同一正应力状态且归一化差有界。取相邻振荡时，极限解 $D$ 由第一步保证非恒定，周期是 $L$，并满足 $D'=D\mathcal G(Z_*)D$，这里 $D\mathcal G$ 表示平均场的导数。
4. **提取频率。** 参数随振荡保持不变。记归一化差的前三个分量为 $\xi,\eta,\zeta$，则

$$
\xi'=\gamma\zeta-\tfrac23q\eta,\qquad
\eta'=q\xi/3,\qquad \zeta'=-2\xi/3.
$$

代入 $q^2=3\gamma$ 和 $3\omega^2=\gamma$ 得到[非零振子](../../SolitonClassification/Limits/VariationFrequency.lean) $\xi''+4\omega^2\xi=0$。因此 $L$ 是 $\pi/\omega$ 的正整数倍。整个论证只在实际轨道上计算，无需先构造邻域上全部初值的返回映射。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.MultipleAudit`。本组 21 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 409 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/MultipleAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 1580 个声明，其中 1225 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
