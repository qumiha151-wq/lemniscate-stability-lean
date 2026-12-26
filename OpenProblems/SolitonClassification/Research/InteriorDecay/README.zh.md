# 在同一时间比例比较两条候选曲线

[四个差分方程](../../SolitonClassification/NearMinimum/RadialDifferences.lean) · [轴向衰减](../../SolitonClassification/NearMinimum/InteriorDecay.lean) · [分类索引](../NearMinimum/README.zh.md)

这里开始直接比较两条实际候选曲线。两条曲线具有相同的振荡标号、同一方向的截面符号及相同截面高度。固定一侧，记两条径向解为 $f,g$，相应的终止时间为 $L,\widetilde L$。

## 变长区间上的精确差分

令 $\ell=\widetilde L/L$，比较 $g(\ell t)$ 与 $f(t)$。差除以共同的正数 $d$，记作 $\Delta$。这个数可以依赖于整条曲线。`Passage.Compare.Equations` 保留了全部非线性项，没有舍掉高阶差分。例如时钟变换满足

$$
 \frac{\ell\nu(\ell t)-\nu(t)}d
 =\frac{\ell-1}{d}\nu(t)\nu(\ell t).
$$

终止时刻的三个径向分量之和的差精确为零。这个条件可直接用于[标量比较估计](../ExponentialControl/README.zh.md)。

## 同一振荡标号下的伸缩因子

[`Vary.along`](../../SolitonClassification/NearMinimum/ChangeOfScale.lean) 给出严格可微映射的归一化差分法则。若两侧长度与标号尺度之比都趋于 1，且 $\Delta(R/R_*)\to U$，则 $(\ell-1)/d\to 4U/3$。若旋转参数 $bR_*^{2/3}$ 的差商趋于 $K$，其极限值为 $B$，则 $b(1+R)^{2/3}$ 的差商趋于 $K+2BU/3$。

## 轴向控制

`Passage.Compare.Aligned` 只在前三个分量上另设[可积权重](../../SolitonClassification/NearMinimum/IntegrableWeight.lean)的差分上界。第四个分量的差分记为 $Z$。由[轴向方程](../../SolitonClassification/NearMinimum/AxialDifference.lean)可得

$$
 |Z'+\nu Z|\le \epsilon_n\nu+C\{\chi(t)^3+\chi(L-t)^3\},
 \qquad \epsilon_n\to0 .
$$

积分因子是 $(1+4t/3)^{3/4}$。`Aligned.axial_bound` 证明 $Z$ 在全段一致有界。`Aligned.interior` 证明它在远离两个端点时一致趋于零，即对任意 $\epsilon>0$，存在固定 $M$，使充分大指标下的整个 $[M,L-M]$ 上都有 $|Z|<\epsilon$。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.InteriorDecayAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1610 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/InteriorDecayAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 1106 个声明，其中 777 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
