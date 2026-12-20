# 从一个极限单根得到一族精确根

设 $F_n(z,y)$ 是一系列端点函数，$z$ 是保留的参数，实数 $y$ 是待调的参数。把 $n\in\mathbb N$ 和极限点 $\infty$ 合起来，令 $F(z,y)$ 取值于收敛实数列的空间，范数为上确界范数。[光滑平均](../SmoothAveraging/README.zh.md)可以提供这类端点数据。

## 结论

假设 $F$ 在 $(a,b)$ 的邻域内光滑，目标序列 $T$ 收敛，并满足

$$
F_\infty(a,b)=T_\infty,\qquad \partial_y F_\infty(a,b)\ne0.
$$

[统一求根定理](../../SolitonClassification/Reflection/SmoothShooting.lean)给出 $N$、$r,c>0$ 和一个光滑映射 $g$。对 $(z,S)$ 在 $(a,T)$ 的同一邻域内、每个 $n\ge N$ 及 $n=\infty$，都有

$$
|g_n-b|<r,\qquad F_n(z,g_n)=S_n,\qquad
c|g_n-y|\le |F_n(z,y)-S_n|\quad (|y-b|<r).
$$

因此每个根都在这个区间内唯一，且 $g_\infty(a,T)=b$。对[固定目标](../../SolitonClassification/Reflection/FixedShooting.lean)和一维参数 $z$，[函数值和导数](../../SolitonClassification/Reflection/UniformGraphs.lean)在较小的固定闭区间上一致收敛。把根代回[轨道或另一个端点函数](../../SolitonClassification/Reflection/SubstituteFamilies.lean)仍保持光滑性，可再次求根。

## 证明要点

- [严格可微的余项估计](../../SolitonClassification/Reflection/SimpleTail.lean)给出所有充分大 $n$ 共用的误差界。
- [同时写出各个分量的方程](../../SolitonClassification/Reflection/SequenceShooting.lean)。对待调参数的偏导是逐项乘以斜率，逆算子就是[逐项相除](../../SolitonClassification/Reflection/ShootingInverse.lean)。
- 隐函数定理先在参考点的端点序列附近求解。[修正有限个目标值](../../SolitonClassification/Reflection/TailTargets.lean)使目标进入该邻域，所有充分大的下标仍精确满足原目标。

具体的反射问题还须核对两个单根条件和修正角的极限。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Reflection.ShootingAudit`。本组 14 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 837 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Reflection/ShootingAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family` 中 280 个声明，其中 218 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
