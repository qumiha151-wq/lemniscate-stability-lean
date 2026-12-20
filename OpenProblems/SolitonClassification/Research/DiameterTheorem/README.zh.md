# 转数为一的闭合纯膨胀解达到最小渐近拐点比

[`diameter_family`](../../SolitonClassification/Ray/SharpSequence.lean) 给出一列光滑单位速闭合纯膨胀解，满足 $k_{ss}+k^3/2=-X\cdot N$。每条的转数为一，所用周期是位置的最小正周期。即使允许平移、旋转、缩放、镜像和重新参数化，这些曲线的图像也两两不相似。这里没有假定或断言嵌入性。

记 $A^2=\max |S|$，$L$ 为最小周期，$N_0$ 为该周期内曲率变号零点数。取 $\gamma$ 为文稿中振子的平均量。沿同一序列，$A,N_0\to\infty$，而且

$$\frac{L}{A}\to 2\sqrt{3\gamma}(1+1/\gamma),\qquad
\frac{N_0}{A^2}\to \sqrt{\frac{3\pi}{8}}.$$

[`inflection_minimum`](../../SolitonClassification/Ray/InflectionMinimum.lean) 把构造和[普遍下界](../../SolitonClassification/Limits/InflectionFloor.lean)合在一起。在 $A\to\infty$ 时，无论允许所有归一化曲线 `Profile`，还是只取转数为一的原始纯膨胀解，可达到的极限值都有上述最小值。这个结论针对序列极限。

## 从构造到常数

- [构造步骤](../DiameterLimit/README.zh.md)从原方程出发，射击、换向、回程和反射闭合都在 Lean 中证明。选取的长径向段在缩放后给出[整段零应力](../WholePath/README.zh.md)。同一直径上的回程应力在内部处处非零。
- [长度与最大应力](../TripLimits/README.zh.md)和[拐点误差](../WaveCount/README.zh.md)确定了两个归一化因子。[半圆积分](../../SolitonClassification/Ray/CentreMass.lean)给出精确常数。[`Series.distinct_roots`](../../SolitonClassification/Ray/SharpInflections.lean)表明计入所有不同的曲率零点也有相同极限。
- [相似图像的曲率关系](../../SolitonClassification/Reflection/ImageRates.lean)给出仿射弧长变换，设其斜率为 $r$。由支撑方程，[在一处曲率非零的邻域](../../SolitonClassification/Ray/PureRigidity.lean)比较 $G'=1-kF$ 得到 $r^4=1$。因此[最大应力不变](../../SolitonClassification/Ray/PureImages.lean)，抽取最大应力严格递增的子列即可区分所有图像。

这一证明对应 [ThreeShapes 第四节](../HighStress/ThreeShapes.tex)。Lean 直接采用支撑方程的增长估计与统一弧段计数，省去了原稿的冻结过渡计算。

## 次阶位置

[回程的微分恒等式](../CorrectedFields/README.zh.md)给出分析横向位置所需的二次量。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Ray.DiameterTheoremAudit`。本组 8 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1335 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Ray/DiameterTheoremAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 1317 个声明，其中 940 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
