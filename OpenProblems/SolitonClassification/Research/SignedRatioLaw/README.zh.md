# 中间尺度的定向判据

沿用[校正方程](../DrivenFlow/README.zh.md)，记 $X=\bar x$、$Y=\bar y$、$W=\bar w$，$\nu$ 为最小相对应力的平方根。引入三个量

$$
L=W(3\gamma+X^2+Y^2),\qquad J=WY,\qquad K=J/\sqrt L.
$$

[`eventually_directed`](../../SolitonClassification/Gap/NoSignChange.lean) 证明，当 $\nu\to0$、$\varepsilon/\nu^3\to0$，充分靠后的每一个支撑周期都满足

$$
|K(t)|>\nu/16\qquad\text{对所有 }t.
$$

因此 $Y$ 不变号。这里没有预设支撑周期长度、总转角或拐点数的上界。

## 一个周期最大值就够

1. [精确导数](../../SolitonClassification/Gap/MomentRates.lean)显示，$J'$ 中旋转引起的主项是 $Wb\gamma$。结合[误差表](../UniformErrors/README.zh.md)得到[归一化导数界](../../SolitonClassification/Gap/RatioRate.lean)。当 $|K|\le\nu/8$ 时，$6X'\ge 3\gamma+X^2+Y^2$。
2. 取[辅助函数](../../SolitonClassification/Gap/AngularBarrier.lean) $G=3000|b|\arctan X+160000 B\varepsilon X/\nu$。上述区域内 $G'>|K'|$。[一致大小估计](../../SolitonClassification/Gap/BarrierSize.lean)给出 $\sup |G|=o(\nu)$。两个数值常数由粗估计选取。
3. 若某处 $|K|\le\nu/16$，当 $\sup |G|\le\nu/128$ 时，周期函数 $\nu G-4K^2$ 的最大值必在 $|K|\le\nu/8$ 内。可那里导数严格为正，与极大值条件矛盾。[`periodic_barrier`](../../SolitonClassification/Gap/PeriodicBarrier.lean) 将这一步单独证明为一般标量引理。

同一证明还给出 $\nu h\le160\sqrt w\,|Y|$，其中 $h=1+|x|+|y|$。这让角速度的绝对误差可以和主项直接比较。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Gap.SignedRatioLawAudit`。本组 15 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1685 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Gap/SignedRatioLawAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Gap` 中 549 个声明，其中 417 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
