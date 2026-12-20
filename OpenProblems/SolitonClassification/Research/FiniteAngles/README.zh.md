# 有限振荡次数时转角方程有几个根？

以下只数[同一个反射解族](../CompactBranch/README.zh.md)的轴比参数。令 $\alpha_j(t)$ 是最小支撑周期中的实际转角，$c$ 是极限转角函数 $F$ 的唯一极小点。固定 $0<l<c<r<1$。

[`complete`](../../SolitonClassification/Reflection/PhysicalMultiplicity.lean) 证明存在 $c_j\to c$，使每个充分大的 $j$ 同时满足

- $\alpha_j$ 在 $[l,c_j]$ 上严格递减，在 $[c_j,r]$ 上严格递增。
- $\alpha_j'(c_j)=0$，$\alpha_j''(c_j)>0$，且 $j^2(\alpha_j(c_j)/\pi-1)\to F(c)$。
- 记 $b=\alpha_j(c_j)$，$L=\alpha_j(l)$，$R=\alpha_j(r)$。对任意实数 $\alpha$，[根的个数](../../SolitonClassification/Reflection/ExactMultiplicity.lean)恰为

$$
\mathbf 1_{[b,L]}(\alpha)+\mathbf 1_{(b,R]}(\alpha).
$$

极小值只计一次，两个外端点都按实际取值计入。若 $\alpha=2\pi m/n$ 是正的既约转角，每个根都给出实际闭合解和首次闭合计数。

## 对固定紧集更方便的用法

- [`at_most_two`](../../SolitonClassification/Reflection/PhysicalMultiplicity.lean) 对 $(0,1)$ 内任意固定紧集及充分大的 $j$，每个角度至多有两个原像。
- [`half_turn_only`](../../SolitonClassification/Reflection/NoExtraRoots.lean) 有一列精确半转参数趋于 $t_*$。任意固定紧集上，充分大的 $j$ 不再有其他半转参数。
- [`two_only`](../../SolitonClassification/Reflection/ExhaustivePairs.lean) 若 $T_j\to d$ 且 $F(c)<d<F(1)$，则缩放转角取 $T_j$ 的两列根分别趋于两个不同的极限。两列根都是单根，在任何固定紧集上排尽其他解。

起始下标可以随紧集变化。定理没有排除轴比趋于 $0$ 或 $1$ 的额外根，也未对所有非对称曲线作计数。

## 证明思路

写 $z(t)=(1-t^2)^2/(4t^2)$，$G_j=j^2(\alpha_j/\pi-1)$。由于 $z'<0$，可用 $G_j'/(Kz')$ 代替转角导数研究零点。由[各阶收敛](../CompactBranch/README.zh.md)，这个商[连同导数收敛](../../SolitonClassification/Reflection/NormalizedSlope.lean)到关于 $z$ 的一次函数 $2Bz+B-D_0$，其中 $B$ 和 $D_0$ 分别为角度多项式中的 `slope` 和 `offset`。它的导数 $2Bz'$ 在紧区间严格为负。因此有限 $j$ 的商也[严格递减](../../SolitonClassification/Reflection/FiniteSlope.lean)。用隐函数定理[跟踪唯一零点](../../SolitonClassification/Reflection/PersistingCritical.lean)即可。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Reflection.FiniteAnglesAudit`。本组 13 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1242 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Reflection/FiniteAnglesAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Reflection.Fold` 中 71 个声明，其中 54 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
