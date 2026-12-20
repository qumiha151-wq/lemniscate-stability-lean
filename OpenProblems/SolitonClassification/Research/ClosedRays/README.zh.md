# 光滑、原始且转数为一的闭合纯膨胀解

[`matched_expanders`](../../SolitonClassification/Ray/PrimitiveExpanders.lean) 把[三项末端条件](../MatchedShots/README.zh.md)变成实际的闭曲线。固定 $0<q\le 10^{-13}$，每个充分大的整数 $n$ 都有一个相应的光滑单位速浸入，满足 $k_{ss}+k^3/2=-X\cdot N$。转角为 $2\pi$，构造的周期是位置的最小正周期。

## 两个反射点

在第二个端点，从相位回到振子的顶点推出 $k_s=0$。结合应力方向和位置条件得到 $\theta=\pi$ 和 $G=0$。在两个反射点分别反向代入支撑方程，由常微分方程唯一性得到[反射恒等式](../../SolitonClassification/Ray/ReflectedFrame.lean)。两次反射复合后，位置、切向和应力有同一个[周期](../../SolitonClassification/Ray/PeriodClosure.lean)，实值角度每周期增加 $2\pi$。方程逐阶给出光滑性。

## 最小周期

若 $a>0$ 也是位置周期，对位置求导可知切向也有周期 $a$。角度在平移 $a$ 后的增量恒为 $\theta(a)$。设已知周期为 $L$，在周期函数 $L\theta(s)-2\pi s$ 的最大值点分别平移 $a$ 和 $-a$，得到

$$L\theta(a)=2\pi a.$$

若 $0<a<L$，则 $0<\theta(a)<2\pi$，这与切向回到原处矛盾。见 [`Trip.primitive`](../../SolitonClassification/Ray/PrimitiveTrip.lean)。

[`Trip.profile`](../../SolitonClassification/Ray/TripProfile.lean) 把曲线接入统一的应力、转数和曲率零点定义。这里的原始性只涉及最小周期，未要求嵌入。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Ray.ClosedRaysAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 440 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Ray/ClosedRaysAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 1130 个声明，其中 792 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
