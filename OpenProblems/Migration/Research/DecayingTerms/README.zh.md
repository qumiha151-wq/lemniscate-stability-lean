# 混合导数交换与负时间衰减

为将[内部波列估计](../InteriorPulse/README.zh.md)推广到时间导数，需要避免在证明正则性时预先假设同样的正则性。

## 只用一个次序的混合导数

[`Time.exchange`](../../Migration/Carrier/WaveFlow/ExchangePartial.lean) 处理两个实变量。假设 $f_t=g$，$f_x=h$，$g_x=k$ 在考察点附近成立，并且 $k$ 在该点连续。那么 $h_t=k$ 在该点成立。

证明先对 $g$ 的空间差商应用一元中值估计，再对 $f$ 的空间差商沿时间使用同一估计。让空间步长趋于零，所得余项界正是 $h$ 在时间方向的可微条件。

## 估计怎样在非线性运算下保留

[`Time.Basic.bound`](../../Migration/Carrier/WaveFlow/DecayingTerms.lean) 从波形的任意阶快变量导数出发，允许有限次求和、相乘、乘光滑参数系数以及取 $(1+f^2)^{-1}-1$。每个结果满足
$$
 |f|\le C|\lambda|e^{r/2}\qquad(r\le0).
$$
这里 $|\lambda|<\delta$，$|h|<1$，慢变量在目标紧集内部，而快变量可取任意实数。常数来自包含边界的紧集。

`Basic.limit` 证明上述运算也保留联合极限。`Basic.past` 给出切换时刻的单侧连续性，`Basic.joint` 给出在负时间交换导数时需要的联合连续性。

## 接续证明

[时间正则性与三个方向的求导](../TemporalClosure/README.zh.md)证明三个方向与时间导数交换，给出非线性运算下的正则性。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WaveFlow.DecayingTermsAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 55 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WaveFlow/DecayingTermsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WaveFlow` 中 1338 个声明，其中 981 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
