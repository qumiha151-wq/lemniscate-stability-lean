# 收缩相位和普通弹性流在同一切片上接续

**已证明的存在性。** 给定任意脉冲族和 `0<κ≤1/10000`，对所有充分大的偶数 `n`，[`paired`](../../Migration/Carrier/MatchedFlow/ActualReference.lean)构造一条相位轨迹。它在过去保持嵌入，长度趋于零并收缩到原点。对充分接近零的每个负时刻 `τ`，同一个解同时给出

* 第 4 节的终点公式与定量误差界；
* 以该切片放大 `n` 倍为初值的光滑普通自由弹性流；
* 把放大后的正高度结论传回物理时间 `T/n⁴` 的定理。

[`actual_solution`](../../Migration/Carrier/MatchedFlow/ActualReference.lean)把非线性方程、加权界、端点迹、周期性和[原坐标下的联合光滑性](../OriginalRegularity/README.zh.md)放在同一个修正解上，因而无需额外假设相位轨迹存在。

## 普通流一侧的精确问题

[`Start` 和 `matched`](../../Migration/Carrier/MatchedFlow/ActualReference.lean)把普通流的输入单独列出。它从 `(n cos q, n H(q))` 出发。[`smooth_remainder`](../../Migration/Carrier/MatchedFlow/ActualReference.lean)从初始公式证明余项也光滑，因而导数界对应真实导数。

**还需证明的高度估计。** 对无界的偶数频率子列，证明上述初值产生的普通自由弹性流在某个正时间满足 `∀ q, Im Z(T,q)>0`。这是充分条件，时间可以依赖于初值。[`switch_of_rise` 和 `gap_of_rise`](../../Migration/Carrier/MatchedFlow/ActualReference.lean)已证明该估计推出切换判据，从而在给定初始总长度时取得任意大的投影间隔。这里最后两个定理仍以高度估计为前提。

## 接续证明

[沿曲线的相对高度方程](../IntrinsicError/README.zh.md)直接沿实际曲线推导相对高度方程，使误差的消去与曲线的朝向无关。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MatchedFlow.ActualReferenceAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1559 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MatchedFlow/ActualReferenceAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MatchedFlow` 中 25 个声明，其中 17 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
