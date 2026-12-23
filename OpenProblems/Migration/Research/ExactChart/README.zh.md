# 从修正方程返回式（2.1）

[`Solves.exact_chart`](../../Migration/Carrier/Correction/ExactChart.lean) 证明，若修正满足[带权方程 `Solves`](../../Migration/Carrier/Correction/ChartEquations.lean)，则把它加到[实际背景](../BackgroundSystem/README.zh.md)上得到的同一组场满足式（2.1）的全部微分恒等式。结论在整条角度线上成立，包含两个转弯点和切换时刻的左导数。

令 $\epsilon=\exp(t/2)$，$s=\sin q$，$c=\cos q$。合成场为
$$
 y=y_p+w+\epsilon Y,\quad b=b_p+\epsilon B,\quad a=\epsilon A_0,\quad I=I_p+\epsilon U.
$$
其中 $z=y'$，$b-a=sr$，$a=b(t,0)$。写 $m=\sqrt{1+2b}(s^2+z^2)$，结论为
$$
 y_t+y''+y=2rcz-2bz'-2ay,\qquad
 [s^2(b-a)]'=\frac{s^2}{m}I,\qquad m_t=I'.
$$

## 质量项为何没有多出的导数

`Solves.m_eq` 给出
$$
 m=D_p(s^2+z_p^2)+P_p+d_\infty^2c^2+\epsilon(MB+2dcY'+P).
$$
前两项之和的导数为 $I_p'$，固定谐波平方的导数为零。最后一项中的 $\epsilon$ 恰好把带移位的时间导数变成普通导数，因此总导数为 $I_p'+\epsilon U'$。中间方程使用的也是这个合成通量。

此处证明了从修正解到原方程的推论。正质量、几何正则性和非线性修正解的存在仍是单独的问题。

## 接续证明

[两个加权界如何保证正质量和曲线简单](../ChartPositivity/README.zh.md)由两个修正界推出严格正的材料密度和整段过去时间的几何正则性。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Correction.ExactChartAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 119 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Correction/ExactChartAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Correction` 中 385 个声明，其中 216 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
