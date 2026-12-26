# 转数公式和零转数时的非零旋转

[`winding_law` 与 `bounded_winding`](../../SolitonClassification/Excess/WindingLaw.lean) · [长度余项索引](../LengthExcess/README.zh.md) · [研究稿式（3）](../HighStress/LogarithmicLength.md)

设 $A^2$ 是最大应力，$L$ 是所给闭合周期的长度，$m$ 是该周期的总曲率除以 $2\pi$。若 $A\to\infty$ 且 $L-\Lambda_* A\to0$，那么

$$
 m\in\{-1,0,1\}\quad\text{最终成立},\qquad
 \left(\frac{\pi b}{4}A^{2/3}\right)^2-c_*^2(1-m^2)\longrightarrow0.
$$

还有带符号的偏移公式。以最大应力方向为实轴，把该点的位置除以 $DA$，记其虚部为 $I$，则 $A^{2/3} I-m c_*\to0$。这里 $c_*<0$，符号随约定的坐标方向确定。

- $m=0$ 时，$|b|A^{2/3}$ 趋于 $4|c_*|/\pi$，所以旋转系数最终非零。
- $|m|=1$ 时，$b A^{2/3}\to0$。这个极限本身不能推出 $b=0$。

只要对数尺度的长度商有上界，上述结论就适用。仅知道 $L/A\to\Lambda_*$ 时可直接使用[旋转系数的三值极限](../PitchQuantization/README.zh.md)。

## 为什么能确定整圈的真实转角

1. [回程上一致收敛](../../SolitonClassification/Excess/UniformReturn.lean)。任意径向内点的观察窗口都留在比较弧之外。由[局部切向恢复](../TangentRecovery/README.zh.md)排除短距离内额外的转圈。
2. [两端的符号](../../SolitonClassification/Excess/EndOrientation.lean)。首次离开径向邻域之前，旋转坐标中的切向避开 $-1$。在首次接触点，切向虚部的符号由冻结轨道确定。
3. [离开后的方向](../../SolitonClassification/Excess/TangentExclusion.lean)。快速时间有界时使用冻结极限。更长时间的控制来自投影增长和应力模的一阶上界。进入振荡弧内部后，应力的实部为负。这三步使切向始终避开 $1$。
4. [连续实值角度](../../SolitonClassification/Excess/AngleSectors.lean)。符号为 $\sigma$ 的一端在峰点的角度落在 $(\sigma\pi-\pi,\sigma\pi+\pi)$。扣除 $\sigma\pi$ 后，两端位于同一开区间，复指数相同，故实数值相等。这样得到精确的 $m=(\sigma_L-\sigma_R)/2$。

两端符号的和给出旋转系数，差给出转数及横向偏移。证明保留同一对子序列符号，消去符号后回到原序列。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Excess.WindingLawAudit`。本组 6 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1579 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Excess/WindingLawAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Excess` 中 1480 个声明，其中 1122 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
