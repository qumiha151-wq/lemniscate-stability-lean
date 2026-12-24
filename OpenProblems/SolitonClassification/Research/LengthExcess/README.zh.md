# 长度接近下界时的旋转系数与长度余项

[长度首项下界](../Period/README.zh.md) · [达到首项的旋转膨胀解](../RotatingFamily/README.zh.md) · [对数修正研究稿](../HighStress/LogarithmicLength.md) · [近等号分类研究稿](../HighStress/NearMinimumClassification.md)

最大应力记为 $A^2$，闭合周期的长度记为 $L$。已证明 $A\to\infty$ 时 $L/A$ 的下极限至少为 $\Lambda_*=2\sqrt{3\gamma}(1+1/\gamma)$。达到这个首项时，极限曲线沿同一直径往返。研究稿进一步考察最小长度与 $\Lambda_* A$ 的差，以及旋转系数能取哪些渐近值。

## Lean 证明

| 证明与核验记录 | 已证明的结论 |
| --- | --- |
| [径向出发的两个符号](../FrozenDeparture/README.zh.md) | 只给定两侧的支撑与应力极限，就能选出同一条极限出发轨道或其镜像。 |
| [两端匹配与漂移积分](../TwoEnds/README.zh.md) | 由位置和应力的收敛求积分。两个方向在中点的读数同时确定旋转系数与横向偏移。 |
| [整列的三个旋转极限](../PitchQuantization/README.zh.md) | 对任意达到长度首项下界的闭曲线序列，证明旋转系数和横向偏移的四个联合极限以及平方和公式。 |
| [应力换元与振荡误差](../PeakResiduals/README.zh.md) | 两个方向共用一组常数，位置的误差比分别估计所有分量时少损失一个余弦因子。 |
| [正弦、余弦比较](../StressTrials/README.zh.md) | 将任意试探曲线的残差转成位置和动量误差，给出保留旋转一阶项的显式公式。 |

## 如何读这些结论

[自相似解分类](../../README.md)给出整体参数化。这里单独研究接近最短长度的范围。局部定理只涉及一段弧，适用于任意曲线时需要验证该弧满足的假设。表内逐项列出已核验的范围。
