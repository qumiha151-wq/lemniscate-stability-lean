# 五个输入与七个归一化输出同时求导

[`Split.Five.normalized`](../../Migration/Carrier/MovingDensity/NormalizedSymbol.lean) 对原稿 `2 末尾与 `3 的衔接给出一个直接结论。写 $d_t=de^t$、$R_t=|\sin q|+d_t$、$Q_t=1+\mu R_t$。实际送入逆算子的三行是
$$
  G=G_0/R_t+G_1,\qquad J=J_0+R_t J_1,\qquad P=R_t P_1 .
$$
其中 $G_0,J_0,P_1$ 逐点至多为 $N$，$G_1,J_1$ 至多为 $\mu N$，所有分量具有相应反射性。代码用三个向量存放五个非零位置，`Split.Five` 同时规定剩余位置为零。

## 统一结论

令 $L$ 为[零阶逆估计因子](../LogarithmicBounds/README.zh.md)。以下每个分量在每个角度的第 $j$ 阶导数，在 $t=0$ 的模都至多为 $j!(16L+18)^j LN$。
$$
 \mu y,\quad z,\quad R_t z_q/Q_t,\quad R_t b,\quad
 I/Q_t,\quad (\mu^{-1}+d_t)b(0),\quad R_t^2 r/Q_t .
$$
这是同时对输入、方程和输出权重求导的结果。第三个权重等于 $1/(\mu+1/R_t)$。最后一个分量在转弯点直接使用公共定义域内的连续商 $r$，无须临时给它赋值。

## 证明步骤

[半径算子及其逆](../WeightFactors/README.zh.md)给出数据曲线在公共空间中的光滑性。坐标取值与求导交换，逐点相对估计给出所有阶的数据范数。再用带变化数据的逆估计以及标量乘积的阶乘界，七个输出共用一个上界。

## 接续证明

[高频质量项与固定上半径](../FullMassBounds/README.zh.md)保留完整质量，控制归一化、半径变换及高频的剩余幂次。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MovingDensity.NormalizedSymbolAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 34 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MovingDensity/NormalizedSymbolAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MovingDensity` 中 545 个声明，其中 355 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
