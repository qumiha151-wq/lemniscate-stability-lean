# 反射构造给出的闭合纯膨胀子

[四倍拐点定理](../../SolitonClassification/Reflection/FourPerCount.lean)证明，给定任何应力下界 $B$，每个充分大的正整数 $j$ 都有峰值应力超过 $B$ 的闭合纯膨胀子，转数为一，恰有 $4j$ 个简单拐点。这里沿用了分类项目的 `Profile` 和 `ClosedUnitFrenetCurve`，满足论文中的单位弧长方程。

## 任意既约有理转角

对[全局反射构造](../GlobalReflection/README.zh.md)产生的任意解，若一次支撑返回对应的角度为 $2\pi m/n$，其中 $m,n$ 为互素正整数，则 [Returned](../../SolitonClassification/Reflection/ReturnedProfiles.lean) 给出下列结论。

| 区间 | 总转角 | 简单拐点数 |
| --- | --- | --- |
| 一次支撑返回 | $2\pi m/n$ | $2j$ |
| 连续 $n$ 次返回的闭合区间 | $2\pi m$ | $2jn$ |

拐点按左闭右开区间计数，起点任取。[最小周期证明](../FirstReturn/README.zh.md)说明非圆极限下充分高频的这些返回都是首次闭合。

## 从相位恢复曲线

设 $r=R\sqrt{w}$，$e=e^{i\psi}$。在归一化相位上取

$$
X=r(x+iy)e,\qquad T=(u-iv)e,\qquad k=rU,\qquad
\frac{dk}{ds}=r^2v,
$$

其中 $s$ 表示物理弧长。用[位置导数](../../SolitonClassification/Reflection/ReflectedPosition.lean)、[单位切向量](../../SolitonClassification/Reflection/ReflectedTangent.lean)和[曲率方程](../../SolitonClassification/Reflection/FrenetScalars.lean)中的精确消去，得到

$$
\frac{dX}{ds}=T,\qquad \frac{dT}{ds}=ikT,\qquad
\frac{d^2 k}{ds^2}+\frac{k^3}{2}=-\langle X,iT\rangle .
$$

[弧长换算](../../SolitonClassification/Reflection/PositiveArclength.lean)全局严格递增，两个反射点之间恰为[半个返回长度](../../SolitonClassification/Reflection/ArclengthSymmetry.lean)。[连续提升的方向角](../../SolitonClassification/Reflection/AccumulatedTurn.lean)给出实数总转角。[振子零点的整数坐标](../../SolitonClassification/Reflection/PhaseCrossings.lean)严格递增，每次返回推进 $2j$，由此得到[精确计数](../../SolitonClassification/Reflection/CountReflections.lean)。

[应力恒等式](../../SolitonClassification/Reflection/StressReturn.lean)为 $|S|=R^2 w$。起点 $w=1$ 给出峰值下界，无需假定有限频率下起点就是最大值。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Reflection.PhysicalReturnsAudit`。本组 20 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 906 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Reflection/PhysicalReturnsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Reflection` 中 770 个声明，其中 597 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
