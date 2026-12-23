# 密度方程的二阶误差与正平方根

[`Patch.Ratio.density_bound`](../../Migration/Carrier/WaveFlow/DensityResidual.lean) 给出修正后的密度方程估计。记 $M=\partial_q+2\beta$，则在 $|h|\le1$ 和 $r<0$ 时，
$$
 |V_r-\partial_\theta J-h M J| \le C|\lambda| h^2 e^{r/2}.
$$
该式和[高度方程估计](../VerticalResidual/README.zh.md)可以在同一个振幅区间和同一个目标紧集上使用。

## 通量的识别

[`Patch.ds_x`](../../Migration/Carrier/WaveFlow/CurrentDerivative.lean) 用两种连续线性求值算子交换快、慢导数。`Ratio.current_exact` 随后将非线性通量还原为
$$
 J=(1+V)(\partial_\theta B+h M B).
$$
`current_zero` 和 `current_h` 分别识别出它在 $h=0$ 的值与导数。`current_source` 验证外层散度在一阶贡献的慢变量项。合并真实密度的时间导数后，`density_remainder` 把整个残差写成已估计的[散度余项](../SignedRemainder/README.zh.md)。

## 参数范围

慢变量求导需要在目标点附近成立的等式。`Patch.prepare` 在目标紧集外再扩张一个单位来构造解，使目标紧集的端点也位于内部。缩小一次共同振幅范围后，$|V|\le 1/2$。`Positive.root` 于是给出
$$
 \sqrt{1+2B} = \frac{1+V}{1+p^2}>0.
$$
这一结论仍在快慢变量分开时成立。回到原角变量需要沿 $\theta=nq$ 求导，并对密度误差作时间积分。

## 接续证明

[代入实际角变量后的高度和通量](../PhysicalFields/README.zh.md)给出原角变量中的高度、通量和密度恒等式。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WaveFlow.DensityResidualAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 47 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WaveFlow/DensityResidualAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WaveFlow` 中 1104 个声明，其中 835 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
