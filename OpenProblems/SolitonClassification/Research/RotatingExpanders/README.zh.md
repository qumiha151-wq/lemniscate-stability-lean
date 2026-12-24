# 旋转膨胀解的总定理

[`rotating_expanders` 与 `for_every_even`](../../SolitonClassification/Spiral/RotatingExpanders.lean) · [分步证明](../RotatingFamily/README.zh.md) · [单位生成元](../UnitRotations/README.zh.md) · [首项公式](../EvenRotations/README.zh.md)

**给定拐点数**　对每个充分大的偶数，存在正、负两个旋转方向的原始闭合解。二者逐点互为镜像，拐点全部单纯，总转数为零，经过中心恰好两次。两条切线横截相交。任意反向相似像与原曲线的交集有限。

**随时间演化**　将上述曲线记为 `X`。以膨胀中心为原点，`a>0` 且 `a²+b²=1`，则在所有 `t≥0` 时，曲线满足

$$
 X_t(s)=(1+4at)^{1/4}
 \exp\!\left(\frac{ib}{4a}\log(1+4at)\right)X(\varphi_t(s)).
$$

这里 `X_t` 表示时刻 `t` 的位置。`φ_t` 是实线上的双射，导数严格为正，并与周期平移交换。`Evolves` 通过[实际速度方程](../../SolitonClassification/MomentPhysical.lean)要求纯法向运动，包括初始时刻的右导数。[时间演化](../../SolitonClassification/MomentGlobal.lean)与[相似公式](../../SolitonClassification/MomentSimilarFlow.lean)均取这条曲线本身的系数与中心。

**不同编号**　只要拐点数不同，无论旋转方向怎样选，两条曲线经任意相似变换后至多有有限个公共点。这个结论对整个编号族成立。

证明使用无限重叠给出的弧长参数变换。为区分自交处的多个参数原像，给每个曲率零点附上整张平移后的映射 `t↦X(s+t)`。最小周期保证一个半开周期内这种标记唯一。相似变换若给出无穷多个公共点，就会在两组零点之间诱导双射，因此两个拐点数相同。

`rotating_expanders` 同时给出全部首项极限。它构造并区分这一族曲线，未断言相同的拐点数只能对应一个相似类。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Spiral.RotatingExpandersAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1540 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Spiral/RotatingExpandersAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Spiral` 中 1779 个声明，其中 1337 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
