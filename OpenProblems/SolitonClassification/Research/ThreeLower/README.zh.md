# 三种两两不相似的镜面对称图像

[`three_primitive`](../../SolitonClassification/Mirror/ThreePrimitive.lean) 将圆极限分支和两种椭圆构造放进同一个定理，对应 [ThreeShapes 第 1 节](../HighStress/ThreeShapes.tex)的存在性部分。

给定 $0<\delta<t_*^2$，可选一个峰值应力门槛。对每个更高的下界 $B$、每个固定正整数 $N$ 和任意误差 $\varepsilon>0$，只要 $M$ 充分大且与 $N$ 互素，就有**至少三种**两两不相似的镜面对称闭合纯膨胀子。每条曲线都在最短几何周期上取参，绕数绝对值为 $N$，有 $2M$ 个简单拐点，$\max |S|\ge B$ 且 $\min w\ge\delta$，其中 $w=|S|/\max |S|$。当 $N=1$ 时三条曲线都嵌入。

| 构造 | $\min w$ 距离下列数值小于 $\varepsilon$ | $M$ 奇数时的旋转群阶 | $M$ 偶数时的旋转群阶 |
| --- | ---: | ---: | ---: |
| 短支撑周期 | $1$ | $M$ | $M$ |
| 第一种长周期 | $t_*^2$ | 1 | 2 |
| 第二种长周期 | $t_*^2$ | 1 | 2 |

## 证明入口

1. [`short_member`](../../SolitonClassification/Mirror/MirrorClass.lean) 把短周期分支的振荡相位对称转为[实际镜面标记](../../SolitonClassification/Mirror/ShortMark.lean)，再计算[旋转群阶数](../../SolitonClassification/Mirror/ShortOrder.lean)。
2. [`short_class`](../../SolitonClassification/Mirror/ShortImage.lean) 证明所有满足同一计数和门槛的短周期解彼此相似，包括反向的情形。
3. 两种长周期图像按[标记应力和曲率符号](../SeparateMarks/README.zh.md)区分。它们与短周期图像的区别来自相似不变量 $\min w$。[`Triple`](../../SolitonClassification/Mirror/ThreeImages.lean) 列出全部条件。

这里已证明短周期类唯一。三种图像的下界本身尚不能排除其他长周期解。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Mirror.ThreeLowerAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1329 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Mirror/ThreeLowerAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Mirror` 中 622 个声明，其中 467 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
