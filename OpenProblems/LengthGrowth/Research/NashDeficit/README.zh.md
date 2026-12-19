# 两种极限形状的核验进度

[原研究稿](TwoShapes.tex) · [非零转数估计](NashDeficit.md) · [返回长度专题](../../../Topics.zh.md#长度增长)

[统一定理与证明](../../Bernoulli/Orientation.zh.md)已在 Lean 中核验。对于全时纯法向自由弹性流，只需某个时刻满足 $U=L\int k^2\,ds\le 4\pi^2+74$，就能确定光滑极限和长度的精确首项系数。

| 情形 | 证明 |
| --- | --- |
| 非零转数 | [固定圆的光滑极限](../../OneTurn/README.zh.md)还覆盖更高的能量范围。 |
| 零转数 | [能量入口](../../Bernoulli/Entry.zh.md)给出小于 $0.299$ 的曲率距离。[静态耗散](../../Bernoulli/Contraction.zh.md)与[实际流的收缩](../../Bernoulli/Evolution.zh.md)适用于整个 $0.325$ 邻域。最后得到[固定双扭线的光滑极限](../../Bernoulli/BernoulliFlow/SmoothLimit.lean)。 |
| 任意转数 | [光滑收敛判据](../Smoothing/README.zh.md)将相应的低阶收敛提升到任意阶。另有[惯性矩与长度增长的等价判据](../../Bernoulli/README.zh.md)。 |

这里核验的是最终定理。原稿的部分中间常数已被直接二次型估计取代。[早期核验记录](NashDeficitVerification.json)反映当时的进度。

稿件中关于一般四次根增长问题的进度说明也早于[对数增长反例](../../LengthGrowth/ActualFlow/SmoothOutcome.lean)。该反例排除了对所有闭浸入曲线统一断言四次根上界的可能。
