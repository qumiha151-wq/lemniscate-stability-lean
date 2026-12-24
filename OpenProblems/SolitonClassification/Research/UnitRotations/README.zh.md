# 单位生成元与两个旋转方向

[`canonical_counts` 和 `canonical_even`](../../SolitonClassification/Spiral/UnitRotations.lean) · [证明索引](../RotatingFamily/README.zh.md) · [首项公式](../EvenRotations/README.zh.md)

[研究稿](../HighStress/RotatingRadialWave.md)取 `a²+b²=1`，射击构造取 `a=1`。两种约定可以精确换算。对任意 `t>0` 和 `σ=±1`，按弧长写

$$ X_*(s)=\big(x(ts),\sigma y(ts)\big)/t. $$

[弹性力与应力的变换](../../SolitonClassification/Spiral/ProfileDilation.lean)给出

$$ a_*=t^4a,\quad b_*=\sigma t^4 b,\quad L_*=L/t,\quad A_*=tA. $$

取 `t=(a²+b²)⁻¹ᐟ⁸`，新生成元的模就等于 1。射击构造中 `b→0`，故 `t→1`。变换后 `a_*→1`，极限长度、拐点密度与交角保持不变，`(b_*/a_*)A_*^{2/3}` 的极限乘以 `σ`。

[周期与几何性质](../../SolitonClassification/Spiral/UnitGeometry.lean)　参数变换给出周期之间的双向对应，以及半开周期区间内曲率零点之间的双射。最小正周期、两个中心原像、总转数为零和零点的单纯性均予保留。镜像具有相同的拐点数。

对每个充分大的偶数，两种旋转方向可使用同一个编号。`opposite` 证明它们的复坐标逐点共轭。若允许反射，它们属于同一个相似类。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Spiral.UnitRotationsAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1539 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Spiral/UnitRotationsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Spiral` 中 1756 个声明，其中 1322 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
