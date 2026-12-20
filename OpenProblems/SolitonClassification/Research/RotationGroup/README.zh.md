# 从图像对称性到旋转群阶数

记 $L_{\rm geo}$ 为最短几何周期，$L$ 为以实际弧长计的最短支撑周期。对于绕数非零的原始相似轮廓，[`rotation_group`](../../SolitonClassification/Mirror/RotationOrder.lean) 证明

$$ |\operatorname{Rot}(X)|=L_{\rm geo}/L. $$

这里统计保持曲线图像的平面旋转，包含恒等变换。曲线允许自交。结论对有无镜面对称的两种情况都成立。

- [`MapsImage.center`](../../SolitonClassification/Mirror/FixedCenter.lean) 表明任意两个轮廓的图像相似变换都保持相似中心。两条曲线分别以自己的相似中心为原点时，平移项为零。
- [`has_mirror`](../../SolitonClassification/Mirror/MirrorLift.lean) 从图像的反射对称出发，得到[法线判据](../IntrinsicGenerator/README.zh.md)的充要性。[`arbitrary_mirrors`](../../SolitonClassification/Mirror/MarkedSymmetryOrder.lean) 证明这类轮廓均为纯膨胀子，且从任意标记 $s$ 起算的 $[s,s+L)$ 恰有两个标记，另一个在 $s+L/2$。
- 对已构造的[两类非相似图像](../SeparateMarks/README.zh.md)，[`Packet.symmetries`](../../SolitonClassification/Mirror/MarkedSymmetryOrder.lean) 给出旋转群阶数。当 $M$ 为奇数时是 $1$，偶数时是 $2$。

## 证明路线

[解析弧的重合定理](../../SolitonClassification/ArcIntersection.lean)把图像相似性[提升](../../SolitonClassification/Mirror/ImageLift.lean)为仿射弧长重标。由非零绕数可定出方向，每个旋转对应一个[保持曲率的弧长平移](../../SolitonClassification/Mirror/RotationLift.lean)。反过来，曲率周期使位置向量按累计转角旋转。[最短周期存在性](../../SolitonClassification/Mirror/LeastCurvature.lean)只用曲率非常数且连续可微。由此得到[旋转群的生成元](../../SolitonClassification/Mirror/RotationGenerated.lean)。如果两个不同的幂在一圈之内相同，它们的弧长差就给出更短的几何周期。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Mirror.RotationGroupAudit`。本组 12 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1320 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Mirror/RotationGroupAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Mirror` 中 525 个声明，其中 398 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
