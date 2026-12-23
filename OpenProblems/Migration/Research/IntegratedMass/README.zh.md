# 式（4.6）的高度残差与密度积分

[`Positive.physical_height_bound`](../../Migration/Carrier/WaveFlow/SampledHeight.lean) 和 [`Positive.physical_mass_bound`](../../Migration/Carrier/WaveFlow/IntegratedMass.lean) 给出同一组内部波形的两条误差界。

| 误差 | 时间范围 | 上界 |
|---|---|---|
| 高度方程 $E_p$ | $t<0$ | $C \lvert\lambda\rvert n^{-1} e^{n^2 t/2}$ |
| 积分后的密度误差 $P_p$ | $t\le0$ | $C \lvert\lambda\rvert n^{-2} e^{n^2 t/2}$ |

两式对 $n\ge1$ 和同一小振幅区间成立。常数可以分别取，或取两者的最大值。位置条件 `Side` 要求在紧集内部，$\sin q\ne0$ 且 $\beta$ 在该点附近等于 $\cos q/\sin q$。

## 高度为何只剩一个逆幂

记 $s=\sin q$，$c=\cos q$，$r=n^2t$。按[物理角变量的求导公式](../PhysicalFields/README.zh.md)，`height_error_eq` 将
$$
 E_p=(y_p)_t+z_p'+y_p-2b_p c z_p/s+2b_p z_p'
$$
化为归一化高度残差乘以 $ns$。原来 $n^{-2}$ 的界因此变成 $n^{-1}$。

## 密度为何保留两个逆幂

`charge_time` 识别出 $s^2V$ 的时间导数与 $I_p'$ 的差为 $n^2s^2$ 乘以归一化密度残差。`rate_integrable`、`defect_integrable` 证明这两部分在整段过去绝对可积，`charge_limit` 证明 $s^2V$ 在负无穷处趋于零。

于是 `mass_error_eq` 把
$$
 P_p=\int_{-\infty}^t I_p'(u)\,du-[D_p(s^2+z_p^2)-s^2]
$$
精确写成上述差值的负积分。应用
$$
 \int_{-\infty}^t e^{n^2 u/2}\,du=2n^{-2}e^{n^2t/2}
$$
就恢复了 $n^{-2}$。积分只需在上端点连续，所以密度结论包括切换时刻。

这两条界对应内部波形本身。高阶时间导数、转弯区域和全局非线性修正还需分别处理。

## 接续证明

[内部波列的存在性与切换高度](../InteriorPulse/README.zh.md)构造共同参数区间内的波列，给出切换高度和任意固定阶的五阶余项。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WaveFlow.IntegratedMassAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 51 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WaveFlow/IntegratedMassAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WaveFlow` 中 1208 个声明，其中 925 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
