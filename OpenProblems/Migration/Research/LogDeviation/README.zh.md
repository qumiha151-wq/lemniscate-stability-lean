# 厚度对数与共同极限的积分偏差

[`Band.limit_both`](../../Migration/Carrier/SlowHeat/LogDeviation.lean) 证明两端极限相同，均为 $d_\infty=e+D_*/L$。`Band.logTail_integral` 给出第 3 节所需的零阶积分界
$$
 \int_{\mathbb R}|\log\widetilde d(t)-\log d_\infty|\,dt
 \le 8L_{J,0}\frac{D_*}{me}.
$$
这里 $e>0$，$D_*\ge0$，$J$ 是[反射延拓](../PositiveReflection/README.zh.md)的匹配阶数。

## 先积分，再对频率求和

`Band.split` 单独取出不衰减的第一谐波。其余奇频 $j\ge3$ 各自有热率 $j^2-1$，在负半轴积分后得到 $1/(j^2-1)$。用 $j/(j^2-1)\le1$ 和 $L\ge m^2/4$，`Band.excess_mass` 将总积分控制在 $4D_*/m$ 以内。

反射后，上界只增加固定因子。因为 $\widetilde d\ge d_\infty\ge e$，对数偏差至多为厚度偏差除以 $e$。这一估计利用了各频率的不同衰减速度，补充了[正阶导数的总变差估计](../LogThickness/README.zh.md)。

## 接续证明

[式（3.1）的厚度条件](../ThinWindow/README.zh.md)代入精确有理指数，得到任意预先指定阶数下的全部厚度条件。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.SlowHeat.LogDeviationAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 12 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/SlowHeat/LogDeviationAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.SlowHeat` 中 234 个声明，其中 184 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
