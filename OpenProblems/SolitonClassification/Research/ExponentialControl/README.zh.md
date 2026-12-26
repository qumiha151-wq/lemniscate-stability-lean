# 两端指数衰减与旋转项

[`Radial.CutPair.weighted`](../../SolitonClassification/NearMinimum/ExponentialControl.lean) · [双侧方程](../BoundaryPair/README.zh.md) · [分类索引](../NearMinimum/README.zh.md)

对于[分类研究稿第 2 节](../HighStress/NearMinimumClassification.md)中由闭合曲线得到的实际候选解，验证式（7）并分离出真实的旋转项。

## 逐点估计

设 $L$ 为一侧径向区间的终止时间，$q=3\lambda$ 是首次截面高度的三倍，$y=(k/r,k_s/r^2,F/r^3)$。`Passage.Depart.exponential` 给出

$$
 |y(t)|\le Kq\left(e^{-t/32}+e^{-(L-t)/32}\right)+20|b|\nu(t),
 \qquad 0\le t\le L .
$$

常数与区间长度无关。若 $b=0$，中间的衰减完全由两个端点控制。按[实际波数的极限](../SharedPhase/README.zh.md)，$|b|=O(\delta_*)$。因此两侧可以用同一常数得到

$$
 |y_j(t)|\le C(q+\sqrt{\delta_*})
 \left(e^{-t/32}+e^{-(L_j-t)/32}+\sqrt{\delta_*}\nu(t)\right).
$$

## 为什么常数不会随区间增长

[`Passage.absorb`](../../SolitonClassification/NearMinimum/CyclicControl.lean) 使用两个标量方程。令 $U=y_1+y_2+y_3$，$E=|y|^2$。对方程 $y'=(y_2,y_3,y_1)+f$ 有

$$
 U'=U+\sum f_i,\qquad E'=U^2-E+2y\cdot f.
$$

从右端向左估计 $U$，再从左端向右估计 $E$。若权重满足 $|H'|\le H/16$，这两个比较给出显式常数。非线性项中正比于未知加权上界的部分可以移回左边。[`Passage.Flow.segment`](../../SolitonClassification/NearMinimum/NonlinearControl.lean) 从固定时间以后应用这个估计，较短的初始段直接用首次截面前的小量界。

## 用于角度积分的另一条界

[`Passage.variation`](../../SolitonClassification/NearMinimum/IntegrableWeight.lean) 给出积分尾项的显式上界。记 $\chi(t)=\sqrt{1000/(1000+t)}$，若 $|z'|\le C(\chi(t)^3+\chi(L-t)^3)$，那么

$$
 |z(t)-z(s)|\le 2000C(\chi(s)+\chi(L-t)),\qquad 0\le s\le t\le L .
$$

`Passage.Depart.enclosed` 将此权重应用于径向解。以上是实际候选解的估计，尚未证明任意外加边界数据都对应一个解。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.ExponentialControlAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1606 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/ExponentialControlAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 938 个声明，其中 665 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
