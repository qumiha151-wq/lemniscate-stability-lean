# 用有限反射延拓负时间剖面

[`moment`](../../Migration/Carrier/TimeFourier/PastExtension.lean) 把切换点的匹配条件化为一次插值。在 $a_i=-(i+1)$，$0\le i\le m$ 上取拉格朗日基函数 $\ell_i$，令 $c_i=\ell_i(1)$。对所有 $j\le m$ 有
$$
 \sum_i c_i a_i^j=1.
$$

## 延拓与衰减

给定 $x\le0$ 上的函数 $f$，在 $x>0$ 令 $Rf(x)=\sum_i c_i f(a_i x)$。`jet_derivative` 验证将第 $j$ 阶左导数按系数 $c_i a_i^j$ 延拓后，微分就得到下一阶延拓，适用于 $j<m$。这包括 $x=0$ 处真正的双侧导数。

对于[快波列](../FastProfiles/README.zh.md)，每个被反射的函数已有 $|f(x)|\le A\exp(x/2)$。由于 $a_i x\le -x$ 对所有 $x\ge0$ 成立，`decay` 直接得到
$$
 |R_j f(x)|\le \left(1+\sum_i|c_i a_i^j|\right)A\exp(-|x|/2).
$$
故快波列在正半轴无需另乘截断函数。该简化依赖负时间的指数衰减，不能直接用于带非零极限的项。

## 接续证明

[指数时间权与傅里叶乘子](../WeightedTransform/README.zh.md)由整线延拓得到时间权下的精确频域恒等式。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TimeFourier.PastExtensionAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 2 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TimeFourier/PastExtensionAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TimeFourier` 中 25 个声明，其中 19 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
