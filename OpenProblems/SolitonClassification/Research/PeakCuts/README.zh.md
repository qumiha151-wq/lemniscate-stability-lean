# 同一应力极大点的两个截点

[`eventual_narrow` 与 `Narrow.refined`](../../SolitonClassification/Excess/PeakCuts.lean) · [首项达到下界的序列](../PitchQuantization/README.zh.md) · [证明索引](../LengthExcess/README.zh.md)

设 $A^2$ 是最大应力，$\delta=A^{-2/3}$。取任意满足 $A\to\infty$、$L/A\to\Lambda_*$ 的闭合自相似曲线序列。对每个充分大的固定常数 $C$，从某一项起可以同时在极大点的两个方向上取

$$
 q=\arccos(30C\delta),\qquad 0\le x\le q .
$$

在这两段上 $r\ge\cos x/2$，因而[换元](../PeakResiduals/README.zh.md)中的下限 $\kappa=\delta$ 不影响微分方程。以下各式用各自方向的位置符号，并沿用[显式试探曲线](../StressTrials/README.zh.md)的定义。Lean 给出

$$
 \|V-n_1\|\le72C^3\delta^2+\frac{C\delta^3}{\cos^2x},\qquad
 \|U-m_1\|\le145C^3\delta^2 .
$$

两个截点还满足

$$
 |\operatorname{Re}U(q)-1|\le1300C^3\delta^2,\qquad
 \|U(q)\|\le1+2500C^3\delta^2,\qquad |r(q)-\cos q|\le13C\delta .
$$

## 截点为何可达

[首次接触论证](../../SolitonClassification/Excess/CommonQuarter.lean)先把比较延伸到 $x=\delta$。在这个短区间末端，未加旋转修正的动量误差已经是二阶。利用 $r\le1$，分别从两侧读出 $|\operatorname{Re}U(0)|\le7C\delta$。这一步只用旋转系数的尺度约束，无须限制横向位移。

[两侧统一估计](../../SolitonClassification/Excess/PeakControl.lean)再排除到达 $q$ 以前的首次接触。由旋转系数和横向位移的联合极限得到全序列所需的常数。代入一次旋转修正后，位置误差在截点仍是二阶。这里还没有使用互补弧的长度估计。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Excess.PeakCutsAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1543 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Excess/PeakCutsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Excess` 中 982 个声明，其中 709 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
