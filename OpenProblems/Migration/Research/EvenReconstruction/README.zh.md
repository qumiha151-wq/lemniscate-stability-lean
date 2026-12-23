# 偶热解的初值重建

[`Regular.recovery`](../../Migration/Carrier/EvenHeat/EvenReconstruction.lean) 验证式（4.10）所需的两组偶热解可以从余弦级数恢复其指定的终端数据。对光滑、偶对称且周期为 $\pi$ 的实函数 $u$，令
$$
 c_n=\frac1\pi\int_{-\pi/2}^{\pi/2} e^{-2inq}u(q)\,dq,\qquad
 \omega_i=2(i+1),\qquad a_i=2\operatorname{Re} c_{i+1}.
$$
则对每个实数 $q$ 都有
$$
 \sum_{i=0}^\infty a_i\cos(\omega_i q)=u(q)-c_0 .
$$

[`circle_coeff` 和 `pair`](../../Migration/Carrier/EvenHeat/HalfPeriodExpansion.lean) 先核对圆周归一化与共轭频率配对。周期分部积分给出 $2ni$ 的导数乘子，进而由 `Regular.rapid` 得到任意自然数 $j$ 下 $\sum_i\omega_i^j|a_i|<\infty$。因此此处的初值等式是逐点成立的，绝对收敛由光滑性推出。

## 接续证明

[偶热解与两端的连续商](../EvenTurns/README.zh.md)证明整个闭半轴的演化方程与联合正则性，并给出两个转弯处的精确极限。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.EvenHeat.EvenReconstructionAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 26 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/EvenHeat/EvenReconstructionAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.EvenHeat` 中 92 个声明，其中 78 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
