# 高频平均与参数导数

反射构造需要解一个端点方程。即使每条轨道都很接近平均轨道，端点函数的导数也可能相差很大。这里在同一个参数邻域上证明轨道和一阶参数导数同时收敛。

## 结论

令 $B_n(s)$ 为一族线性采样算子，范数不超过 $1$。具体的[周期采样](../../SolitonClassification/Reflection/PeriodicSampler.lean)把周期函数 $v$ 取值于 $r_n s$，其中 $r_n\to+\infty$。在 $n=\infty$ 处取周期平均。允许对几个分量同时[采样](../../SolitonClassification/Reflection/ProductSampler.lean)。

设 $F$ 在开集 $U$ 上光滑，参数 $q_n(u)$ 和初值 $x_n(u)$ 作为收敛序列值的映射在 $a$ 的邻域内光滑。若已知 $u=a$ 处一条留在 $U$ 内的平均解，则[光滑平均定理](../../SolitonClassification/Reflection/SmoothAveraging.lean)给出同一邻域内所有充分大 $n$ 及 $n=\infty$ 的解

$$
z_n'(s)=B_n(s) F(q_n(u),z_n(s)),\qquad z_n(0)=x_n(u),\quad 0\le s\le1.
$$

在有限维参数空间中，[一致收敛定理](../../SolitonClassification/Reflection/CompactFamilies.lean)给出一个固定的正半径闭球，使得

$$
\sup_{u,s}\big(\|z_n(u,s)-z_\infty(u,s)\|+
\|D_u z_n(u,s)-D_u z_\infty(u,s)\|\big)\longrightarrow0 .
$$

这里的导数对外部参数 $u$ 求取。沿时间 $s$ 的速度仍可快速振荡。

## 为什么一次隐函数定理就够了

1. 把所有频率连同极限点放在一个[紧空间](../../SolitonClassification/Reflection/CompactIndex.lean)里。采样后再[积分](../../SolitonClassification/Reflection/IntegralOperator.lean)，便得到作用于连续路径的有界线性算子。
2. [逐点代入](../../SolitonClassification/Reflection/PointwiseSmooth.lean)保持光滑性。线性化的 Volterra 算子 $A$ 满足 $\|A^k\|\le M^k/k!$，所以 [ $I-A$ 可逆](../../SolitonClassification/Reflection/VolterraInverse.lean)，无需缩短时间区间。
3. 把中心平均轨道复制到每个频率，有限频率会产生残差。保留[前有限项的修正](../../SolitonClassification/Reflection/SmoothTail.lean)，尾部就满足原方程。最后利用参数闭球和单位方向球的紧性得到[导数估计](../../SolitonClassification/Reflection/UniformDerivatives.lean)。

这一步解决了反射构造的光滑依赖问题。应用到具体曲线时，仍需给出平均参考轨道并检验端点条件。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Reflection.AveragingAudit`。本组 28 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 824 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Reflection/AveragingAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family` 中 182 个声明，其中 134 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
