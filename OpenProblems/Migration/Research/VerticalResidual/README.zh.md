# 高度方程的一阶抵消与二阶误差

[`Patch.Ratio.vertical_bound`](../../Migration/Carrier/WaveFlow/VerticalResidual.lean) 给出高度方程的定量估计。在同一个紧集和振幅区间上，对 $|h|\le1$、$r<0$ 和任意快变量 $\theta$，有
$$
 |Y_r+D^2Q-2h\beta B p+h^2Y| \le C|\lambda| h^2 e^{r/2}.
$$
这里 $Y=P+hU$ 采用[归一化高度](../CorrectedFields/README.zh.md)。`Patch.height_time` 证明速度表达式等于真实的时间导数。

## 为什么有两个不同的混合项

令 $L=\partial_q+\beta$。斜率 $p$ 是 $(\partial_\theta+hL)Y$。取快导数和取总导数会给出不同的一阶项。[`slopeX_h` 和 `bend_h`](../../Migration/Carrier/WaveFlow/LeadingDerivatives.lean) 分别证明
$$
 \partial_h p_\theta(0)=U_{\theta\theta}+LP_\theta,\qquad
 \partial_h Q(0)=U_{\theta\theta}+2LP_\theta.
$$
密度通量用前一式，高度方程用后一式。对 $D(1+p^2)=1+V$ 求导后，因 $1+p^2>0$，`ratio_h` 识别出 $D$ 的导数就是先前构造的比例修正。

## 抵消

`vertical_zero` 用零阶方程消去常数项。`vertical_h` 用一阶方程消去线性项。`height_remainder` 随后把实际残差识别为[泰勒余项](../SignedRemainder/README.zh.md)。该估计针对内部周期波形，尚未处理转弯处和闭曲线拼接。

## 接续证明

[密度方程的二阶误差与正平方根](../DensityResidual/README.zh.md)证明二阶密度残差，统一两式的参数范围并确认正平方根。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WaveFlow.VerticalResidualAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 45 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WaveFlow/VerticalResidualAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WaveFlow` 中 1063 个声明，其中 800 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
