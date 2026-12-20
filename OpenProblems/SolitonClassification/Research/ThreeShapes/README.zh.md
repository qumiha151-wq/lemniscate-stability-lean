# 镜面对称的原始闭曲线恰有三种形状

[`exactly_three`](../../SolitonClassification/Mirror/ThreeShapes.lean) 在 Lean 中直接计数图像相似类。[`mirror_classification`](../../SolitonClassification/Mirror/MirrorClassification.lean) 同时给出三个代表、两两不同、覆盖所有符合条件的图像以及各自的旋转群和标记性质。对应[研究稿第一节](../HighStress/ThreeShapes.tex)中镜面对称部分。

## 适用范围

采用归一化的非圆闭合自相似轮廓。用 $A^2=\max|S|$ 表示峰值应力，$w=|S|/A^2$ 表示相对应力，$a_*$ 表示选定的非圆椭圆轴比。

固定绝对绕数 $N\ge1$ 和 $0<\delta<a_*^2$。存在 $A_0>0$，使得对每个 $A_{\min}\ge A_0$ 以及每个充分大且与 $N$ 互素的整数 $M$，满足下列条件的图像相似类恰有三个。

* 按最短几何周期计数，绝对绕数为 $N$，拐点数为 $2M$。
* $A\ge A_{\min}$ 且 $\min w\ge\delta$。
* 曲线的图像关于一条直线对称。

平移、转动、缩放或反射后的同一形状只计一次。[相似类集合](../../SolitonClassification/Mirror/SimilarityCount.lean)直接用图像定义，也适用于有自交的浸入。三个代表均为纯膨胀解，拐点都是简单零点。$N=1$ 时三个代表都没有自交。

## 如何区分

| 代表 | 最小相对应力趋向 | 旋转群阶数 | 区分条件 |
| --- | --- | --- | --- |
| 短周期 | $1$ | $M$ | 每个最短支撑周期有两个拐点 |
| 长周期一 | $a_*^2$ | $M$ 奇时为 1，偶时为 2 | 奇时两个高点，偶时高点曲率为正 |
| 长周期二 | $a_*^2$ | $M$ 奇时为 1，偶时为 2 | 奇时两个低点，偶时高点曲率为负 |

[镜面标记定理](../../SolitonClassification/Mirror/MarkArrangement.lean)在一个最短曲率周期内计点。高点和低点指相对应力分别趋向 $1$ 和 $a_*^2$ 的点。偶数情形有一高一低，曲率符号按正绕数方向读出。应力逼近的误差可以任取正数，充分大的 $M$ 随误差改变。

## 核心论证

先[构造三个不同的图像](../ThreeLower/README.zh.md)。对任意其他镜面对称解，沿[半个几何周期](../GeometricHalf/README.zh.md)把实际运动还原成[精确射击解](../PhysicalFlight/README.zh.md)。正曲率标记的参数只有[两种主轴极限](../ParameterLimits/README.zh.md)。每种主轴配两个转角符号，由局部唯一性与[四种标记的配对](../LongExhaustion/README.zh.md)排除额外长周期类。

本定理以互素性为假设，结论不涉及没有镜面对称的图像，也没有覆盖最小相对应力趋于零的情形。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Mirror.ThreeShapesAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1367 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Mirror/ThreeShapesAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Mirror` 中 869 个声明，其中 650 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
