# 两个变化项保持原有权重

[`Params.estimate`、`linear_bound` 和 `quadratic_bound`](../../Migration/Carrier/MovingDensity/WeightPreservation.lean) 直接使用原方程的七项解范数。记 $R=|\sin q|+d$，三个输入权重按行依次为 $\mu+1/R$、$1+\mu R$ 和 $R$。设状态的解范数至多为 $K$，原右端的输入范数至多为 $L$。

## 两个关键不等式

对[导数方程](../LogEquation/README.zh.md)中的 $U$，有
$$
 d|r|\le R|r|\le K(\mu+1/R),\qquad d|c z|\le RK .
$$
因此 $Us$ 的输入范数至多为 $2K$。

对 $V$，第三行由 $d^2|b|\le RK$ 控制。第二行用 $M(b_q+2cr)=I+J$，得到
$$
 |d^2c^2(b_q+2cr)|\le |I+J|\le(K+L)(1+\mu R).
$$
这里 $d^2 c^2/M\le1$ 在转弯点同样成立。故 $Vs$ 的输入范数至多为 $K+L$，没有额外的负次厚度因子。

## 接续证明

[对数厚度的阶乘估计](../LogarithmicBounds/README.zh.md)给出显式阶乘界及逆算子关于两个复参数的局部解析性。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MovingDensity.WeightPreservationAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 31 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MovingDensity/WeightPreservationAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MovingDensity` 中 366 个声明，其中 231 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
