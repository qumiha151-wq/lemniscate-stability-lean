# 保持正性的有限反射

原稿在式（4.8）后为厚度单独安排了正时间参数。这里证明，同一个[有限反射算子](../PastExtension/README.zh.md)也能延拓所有非负热率的指数函数，并保持它们严格为正。

## 交错系数为何给出正值

对 $r\ge0$，$t\le0$ 时取 $R_m(r,t)=e^{rt}$。当 $t\ge0$ 时，写 $y=e^{-rt}$。用 $c_i$ 表示节点 $-(i+1)$ 对 $1$ 的拉格朗日插值系数。[`Reflection.positive_formula`](../../Migration/Carrier/SlowHeat/PositiveReflection.lean) 验证
$$
 R_m(r,t)=\sum_{i=0}^m c_i y^{i+1}
 =y\sum_{j=0}^m(j+1)(1-y)^j \ge y .
$$
关键是换一组多项式基。$P_j(X)=(X+1)\cdots(X+j)/j!$ 在节点 $-(i+1)$ 处等于 $(-1)^j\binom ij$，在 $1$ 处等于 $j+1$。将 $y\sum_j P_j(X)(1-y)^j$ 分别在这些点求值，两种表达式随即相等。

## 光滑性和导数

`Reflection.derivative` 逐阶验证切换时刻的左右导数匹配。`Reflection.jet_bound` 与 `Reflection.relative` 对 $0\le j\le m$ 给出
$$
 |\partial_t^j R_m(r,t)|\le L_{m,j} r^j e^{-r|t|}
 \le L_{m,j} r^j R_m(r,t).
$$
阶数可以预先任意选定。这里的正性用于由非负系数构成的厚度，不要求正时间的延拓继续满足热方程。

## 接续证明

[全实轴上的正厚度及其导数](../ExtendedThickness/README.zh.md)将反射作用到真实厚度，并给出供对数估计使用的统一控制函数。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.SlowHeat.PositiveReflectionAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 9 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/SlowHeat/PositiveReflectionAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.SlowHeat` 中 151 个声明，其中 117 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
