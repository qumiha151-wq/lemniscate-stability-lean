# 走完整个闭合周期后，极限是椭圆还是圆环？

下列两种极限都用实际峰值尺度 $A=\sqrt{\max|S|}$，并取相似中心为平面原点。[`one_period`](../../SolitonClassification/Reflection/CompactPictures.lean) 验证了任意起点的一整段闭合周期恰好给出同一个非空紧集 $K_j$。

| 同一反射构造的两种闭合方式 | 整个图像的 Hausdorff 极限 |
| --- | --- |
| [`together`](../../SolitonClassification/Reflection/ImageLimits.lean) 每个支撑周期精确转过 $\pi$，首次闭合需要两段 | 半轴为 $D$ 和 $Dt_*$ 的椭圆周线。每条充分晚的曲线都嵌入，转数为一，有 $4j$ 个简单拐点 |
| [`growing_denominators`](../../SolitonClassification/Reflection/ImageLimits.lean) 支撑转角为既约分数 $2\pi m_j/q_j$，分母 $q_j\to\infty$ | 闭圆环 $\{z:Da\le |z|\le D\}$。每个 $0<a<1$ 都可实现，包括 $a=t_*$ |

两个构造在有界相位区间内都[一致趋于椭圆参数曲线](../EllipseImage/README.zh.md)。按[实际缩放弧长](../ArcEllipse/README.zh.md)观察也有相同的局部极限。即使极限应力比同为 $t_*^2$，整周期点集的两个极限仍有[严格正的 Hausdorff 距离](../../SolitonClassification/Reflection/DifferentLimits.lean)。圆环描述点集的极限，单条曲线仍是一维闭合浸入。

## 定量证明

假设一段四分之一椭圆上的位置误差小于 $\varepsilon$，实际支撑转角的既约分母为 $q$。[`comparison`](../../SolitonClassification/Reflection/AnnularDistance.lean) 证明

$$
d_H(K,\{z:Da\le |z|\le D\})\le \varepsilon+\frac{\pi D}{q}.
$$

- 从曲线到圆环，旋转与反射保持模长。全曲线的每个模长已在第一段取到，误差至多 $\varepsilon$。
- 从圆环到曲线，[介值定理](../../SolitonClassification/Reflection/RadiusSweep.lean)先确定半径。由[贝祖等式](../../SolitonClassification/Reflection/LatticeTurns.lean)，既约分数产生所有 $2\pi/q$ 的整数倍旋转。在其中[取最接近的方向](../../SolitonClassification/Reflection/MeshRadius.lean)，角误差至多 $\pi/q$，位置误差至多增加 $\pi D/q$。

这也给出[适用于任意分母趋于无穷的反射解列的定理](../../SolitonClassification/Reflection/WholePeriods.lean)，无需预设分母的增长速度。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Reflection.WholeImagesAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1206 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Reflection/WholeImagesAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Reflection.Rings` 中 33 个声明，其中 31 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
