# 由时间积分控制整个时间段

[`strong_inverse`](../../Migration/Carrier/TraceSpace/StrongInverse.lean) 为同一个变系数解算子给出两类估计。对正的光滑双周期主系数，取样为 $\alpha_N$。在固定有限时间窗内取任意闭子区间 $[a,b]$，考虑

$$
u_t+dL^4u+\alpha_N u_{xxxx}=f,\qquad u(a)=0.
$$

记 $A_j$ 为各傅里叶系数的时间上确界乘权 $(1+|m/N|)^j$ 后求和，$I_j$ 为将上确界换成时间积分所得的量。对充分大的 $L$，存在同一解算子使得

$$
A_j(u)\le H I_j(f),\qquad
I_j(\partial_x^i u)\le B L^{i-4} I_j(f),\qquad
A_j(\partial_x^i u)\le B L^{i-4} A_j(f),\quad 0\le i\le4.
$$

对两个解之差也成立。常数 $B,H,d$ 及 $L$ 的下界均可在所有正整数 $N$、子区间和允许的 $L$ 上共用。这里输入仍有连续系数和有限的 $A_j$，但前两项的右边只用积分量。

## 为什么要保留两类估计

[第一段比较](../FirstComparison/README.zh.md)给出的曲线放大后，高阶空间导数可以很大。取 $j=1$ 时，第一项控制每一时刻的斜率，第二项允许高阶导数集中在很短的时间内。

* [`path_estimates` 和 `solve_mass`](../../Migration/Carrier/TraceSpace/TraceGain.lean) 用同一个指数核证明逐模估计。最高阶项的积分增益常数保留为一。
* [`corrected_mass`](../../Migration/Carrier/TraceSpace/IntegratedResidual.lean) 逐次估计变系数产生的乘积误差。余项在积分范数下也能缩小一半，所以可直接估计已经求出的修正源项。
* [`simultaneous`](../../Migration/Carrier/TraceSpace/StrongInverse.lean) 将两组估计合在同一个算子上。

这是第二段比较所需的线性结论。非零初值和非线性乘积还需要单独处理。

## 接续证明

[高频相消时仍有效的乘积估计](../GradedEmbeddingLaw/README.zh.md)用带频率上界的展开证明双范数乘积估计和不动点定理。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TraceSpace.StrongInverseAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 788 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TraceSpace/StrongInverseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TraceSpace` 中 61 个声明，其中 41 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
