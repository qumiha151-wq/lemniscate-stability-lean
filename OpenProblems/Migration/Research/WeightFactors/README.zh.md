# 变化权重及其倒数的相对估计

[`factor_control`、`reciprocal_control` 和 `unweight_smooth`](../../Migration/Carrier/MovingDensity/WeightFactors.lean) 处理归一化时出现的标量因子。若 $a\ge0,b>0$，令 $F(t)=a+be^t$，则
$$
 |F^{(j)}(0)|\le j! F(0),\qquad
 |(1/F)^{(j)}(0)|\le j!16^j/F(0).
$$
这同时处理 $R=|\sin q|+de^t$、$1+\mu R$ 和 $1/\mu+de^t$。第二个界由 $F(1/F)=1$ 求导后用[几何级数估计](../LogarithmicBounds/README.zh.md)归纳得到。

## 两个层次的光滑性

标量乘积的阶乘界可以直接组合。若两因子的第 $j$ 阶界分别是 $j!A^j N$ 和 $j!B^j K$，乘积有界于 $j!(A+B)^j NK$。

在整个角变量的上确界范数中，乘以 $R$ 是反射对称数据空间上的可逆算子。其逆就是逐点除以 $R$。这给出算子范数下的光滑性，故可先在数据空间中求导再取任意角度的值。

## 接续证明

[五个输入与七个归一化输出](../NormalizedSymbol/README.zh.md)完成五个实际输入到七个归一化输出的统一阶乘估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MovingDensity.WeightFactorsAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 33 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MovingDensity/WeightFactorsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MovingDensity` 中 445 个声明，其中 297 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
