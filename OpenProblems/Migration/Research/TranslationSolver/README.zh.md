# 物理时间中的平移方程

[`uniform_inverse`](../../Migration/Carrier/TwoModes/TranslationSolver.lean) 把[两个样本提取出的平移系数](../TranslationInput/README.zh.md)送入[相位线性化的右逆](../PhaseInverse/README.zh.md)。选择矩阵乘子、宏观右逆、两个取样频率和常数以后，结论对每一组周期雅可比特征基及每一个正的时间缩放都成立。

记 $p,q$ 为所恢复的平移分量，$Z=Y_a$ 为切向量。时间关系为 $t=\sigma\tau$。令 $W=\sigma U$，$v=U_\tau$，$P$ 为宏观的空间二阶作用。两种时间范数下的解均满足[精确的傅里叶行方程](../../Migration/Carrier/TwoModes/PhysicalResponse.lean)

$$
v=Z(p,q)+P W.
$$

这里 $Z(p,q)$ 表示把乘以 $Z$ 这一实线性映射作用到两分量复化空间。连续输入和可积输入的选取线性且相容。解满足

$$
\|v\|_{0,s}+\|W\|_{2,s}\le C\|f\|_{0,j,s}\quad(s=1,\infty),
\qquad \|U\|_{0,\infty}\le C\|f\|_{0,j,1}.
$$

右端是原双频率输入的范数，慢频率用零阶权，快频率用 $j$ 阶权。这一步尚未平滑慢频率，高阶空间误差需单独估计。

## 接续证明

[长周期水平位移的高阶估计](../HorizontalCandidate/README.zh.md)用一个权重控制全部额外导数，误差与中心频带宽度成正比。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TwoModes.TranslationSolverAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 556 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TwoModes/TranslationSolverAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TwoModes` 中 157 个声明，其中 106 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
