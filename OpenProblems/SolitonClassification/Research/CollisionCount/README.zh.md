# 从拐点数到横截双点数

一个最短周期内若有 $2M$ 个拐点，则恰有 **$M(N-1)$ 个不同的自交点**。每个自交点只有两支，切线不平行。因而当且仅当 $N=1$ 时曲线简单。

## 适用范围

在归一化的闭合相似轮廓中，固定绝对转数 $N\ge1$ 和常数 $\delta>0$。要求所取周期是位置函数的最短正周期，且最小应力至少为最大应力 $H=A^2$ 的 $\delta$ 倍。结论在 $H$ 充分大时成立，门槛只依赖 $N,\delta$。曲线可以没有任何镜面对称。

- [`inflections_to_points`](../../SolitonClassification/Counting/InflectionsToPoints.lean) 可直接代入拐点数。拐点和自交点的原像可以分别在任意起点的半开周期内计数。
- [`primitive_crossings`](../../SolitonClassification/Counting/CrossingTheorem.lean) 同时给出 $M$ 的存在性、正性、与 $N$ 的互素性和所有曲率零点的单性。

## 为什么计数恰好减半

1. [整周期的区间定理](../UniformGrid/README.zh.md)对每个半波和每个非零返回编号给出一对参数。[覆盖](../../SolitonClassification/Counting/PairCoverage.lean)和[唯一性](../../SolitonClassification/Counting/PairUniqueness.lean)把它们与真实周期参数对应起来。若两对参数的第一项相同，半波位置确定，互素性又使返回编号唯一，所以第二项也相同。
2. [`Grid.visit_count`](../../SolitonClassification/Counting/VisitCount.lean) 由此数出 $2M(N-1)$ 个不同的自交参数。[`DoubleOnly.every`](../../SolitonClassification/Counting/EveryPeriod.lean) 证明每个自交点在任意半开周期中的全部原像恰为两个不同的参数，且其切向量行列式非零。
3. 把每对参数中较早者、较晚者分别取出，[两组各自与几何交点一一对应](../../SolitonClassification/Counting/TwoVisits.lean)。两组互不相交，合起来恰为全部自交参数。

[`self_iff`](../../SolitonClassification/Counting/GeometricPoints.lean) 还给出与选定起点无关的定义。只要两个参数之差严格介于零和一个周期之间且位置相同，就得到一个自交点。这排除了闭合端点造成的重复。

计数证明涵盖偶数 $N$ 的相反相位。[交角极限](../AngleLaw/README.zh.md)给出相反相位的首项常数。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Counting.CollisionCountAudit`。本组 15 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1621 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Counting/CollisionCountAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Sheets.Counting` 中 383 个声明，其中 280 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
