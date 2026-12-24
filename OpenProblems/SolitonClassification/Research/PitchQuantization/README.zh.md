# 首项长度达到下界时的旋转系数

[`quantization` 与 `quantization_A`](../../SolitonClassification/Excess/PitchQuantization.lean) · [分步证明](../LengthExcess/README.zh.md) · [研究稿式（2）、（9）、（10）](../HighStress/LogarithmicLength.md)

取任意非圆闭合自相似曲线序列，允许单位生成元或膨胀系数为 1，允许任意闭合周期。令 $A^2$ 为应力最大值，$L$ 为该周期的弧长。只要求

$$
 A\to\infty,\qquad L/A\to\Lambda_*=2D(1+1/\gamma),\qquad D=\sqrt{3\gamma}.
$$

在任一最大应力点将应力方向旋至正实轴，将该点的位置除以 $DA$，记其虚部为 $v$。设 $b$ 为旋转系数，

$$ B=\frac{\pi b}{4}A^{2/3},\qquad V=v A^{2/3},\qquad c_*=D^{1/3}C_{\rm f}<0. $$

## 结论

* $B$ 到 $\{0,c_*,-c_*\}$ 的距离趋于零。
* $(B,V)$ 到 $\{(c_*,0),(-c_*,0),(0,c_*),(0,-c_*)\}$ 的距离趋于零。
* $B^2+V^2\to c_*^2>0$。这个结论对整列成立，无需固定符号。

## 如何从曲线得到两个符号

1. [两种定向](../../SolitonClassification/Excess/OrientedCharts.lean)　设最大应力点的位置为 $X$，选 $e=\pm1$ 表示两个方向。快速弧长单位是 $(DA)^{-1/3}$。中点的实际读数恰为 $e\,\operatorname{Im}((a+ib)X/(DA))/(D(DA)^{-2/3})$，所以换向时有精确的反号关系。
2. [首项取等](../../SolitonClassification/Excess/SaturatedDiameter.lean)　由[极限轨道](../Period/README.zh.md)恢复两侧的径向位置和切线，再验证整个半条振荡弧的位置和应力极限。两端都满足[局部匹配定理](../TwoEnds/README.zh.md)。
3. [换回峰值归一化](../../SolitonClassification/Excess/PitchQuantization.lean)　取子列固定两个符号后，$B$ 趋于 $-(\sigma_L+\sigma_R)c_*/2$，$V$ 趋于 $(\sigma_L-\sigma_R)c_*/2$。首项取等保证中点的实部趋于零，故变换后读数中的旋转误差也趋于零。再对任意子列重复选择，得到整列的距离与平方和极限。

这里确定了旋转系数的可能首项。要由转数在这三个值中作出选择，还需控制实际切线的整周转角。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Excess.PitchQuantizationAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1535 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Excess/PitchQuantizationAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Excess` 中 550 个声明，其中 397 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
