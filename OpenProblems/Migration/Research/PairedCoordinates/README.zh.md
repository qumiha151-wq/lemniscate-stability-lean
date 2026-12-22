# 右逆输出的 24 个实分量

[`ordinary` 和 `exceptional`](../../Migration/Carrier/Orbit/PairedCoordinates.lean) 把[几何右逆](../GeometricInverse/README.zh.md)的系数估计变成[慢背景与总场](../CoupledProduct/README.zh.md)的函数估计。若输入满足大小 $M$ 的强估计，各分量的界均为 $(C_{\rm col}+C)M$，只有使用的估计类型不同。

| 分量 | 实维数 | 估计类型 |
|---|---:|---|
| 水平斜率 $U_x$ | 2 | 弱 |
| $\partial_x^rU$，$2\le r\le6$ | 10 | 强 |
| $\partial_\tau\partial_x^rU$，$0\le r\le2$ | 6 | 强 |
| $\partial_x^rV$，$0\le r\le4$，以及 $V_\tau$ | 6 | 强 |

这里 $C$ 是水平求解常数，$C_{\rm col}$ 为 [`cost`](../../Migration/Carrier/Orbit/ColumnBounds.lean)。它们均可不依赖长周期中的单元数 $n$。

## 水平斜率的上确界

单独使用时间上确界估计时，斜率可能多出因子 $n$。慢背景右端有 $1/n$，足以抵消这个因子。[`channel_peak`](../../Migration/Carrier/Orbit/PhysicalChannels.lean) 则用局部变化的时间积分控制斜率的上确界。将两部分相加，得到总场斜率的统一上界。

`coordinate_sub` 还证明在函数层面相减与先对输入相减再求解一致，供[多项式余项估计](../PolynomialEstimate/README.zh.md)使用。

## 接续证明

[五个几何量的联合估计](../FiveBounds/README.zh.md)证明两个斜率列在其余四行恒为零，并把方向导数等式连续延拓到时间端点。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Orbit.PairedCoordinatesAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 600 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Orbit/PairedCoordinatesAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Orbit` 中 67 个声明，其中 50 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
