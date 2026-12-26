# 任意闭合周期的对数下界与达到条件

[`logarithmic_liminf` 和 `physical_lower`](../../SolitonClassification/Excess/LogarithmicLower.lean) · [`Critical.attainment`](../../SolitonClassification/Excess/AttainmentCriterion.lean) · [证明索引](../LengthExcess/README.zh.md)

取任意非圆闭合自相似曲线，令 $A^2$ 是最大应力，$L$ 为任意闭合周期的弧长。单位生成元或单位膨胀系数均可。记 $\omega=\sqrt{\gamma/3}$、$D=3\omega$、$\Lambda_*=2(D+1/\omega)$、$c_*=D^{1/3}C_{\rm f}$。则

$$
 \liminf_{A\to\infty}
 \frac{(L-\Lambda_* A)A^{1/3}}{\log A}
 \ \ge\ \frac{2c_*^2}{3\omega}>0 .
$$

Lean 采用一致形式。对每个严格小于右端的常数，存在统一的 $A$ 下限，使得所有这些周期的商都超过该常数。没有转数、最小应力、长度上限或收敛速度条件。

## 从一段弧到整个周期

若下界失败，可选出对数商有上界的反例序列。[首项的一致下界](../Period/README.zh.md)随即推出 $L/A\to\Lambda_*$。于是[中间弧的长度公式](../LogarithmicArc/README.zh.md)适用。这段弧最终短于一个周期，剩余弧的长度至少为两截点的弦长。

取 $\delta=A^{-2/3}$。将坐标轴旋到应力极大点处的应力方向，沿向内方向投影回程。由[两个截点的位置估计](../PeakCuts/README.zh.md)，投影长度除以 $A$ 为 $2D+O(\delta^2)$。这里的误差小于 $\delta^2\log A$ 的量级，所以中间弧的对数项保留下来。

## 何时达到下界

沿任意首项取等的序列，以 $J$ 表示回程弧长减去上述有向投影长度，再除以 $A$。在每个充分大的固定截断参数下，Lean 证明

$$
 \frac{(L-\Lambda_* A)A^{1/3}}{\log A}\to\frac{2c_*^2}{3\omega}
 \quad\Longleftrightarrow\quad
 \frac{J}{\delta^2\log A}\to0 .
$$

同时，只要对数商有上界，就有 $L-\Lambda_* A\to0$。只要这一绝对误差趋零，回程在原始弧长单位下的投影损失 $AJ$ 也趋零。[旋转膨胀解](../SharpLength/README.zh.md)达到这个下界，两个旋转方向都可以实现。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Excess.AttainmentCriterionAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1548 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Excess/AttainmentCriterionAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Excess` 中 1139 个声明，其中 840 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
