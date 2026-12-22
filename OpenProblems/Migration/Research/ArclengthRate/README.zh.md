# 弧长变化与接缝

[`first_variation`](../../Migration/Carrier/ArcGauge/FirstVariation.lean) 在每个闭时间段上证明子弧长的变化公式。设 $\ell(t,x)=\int_0^x |X_y|\,dy$，$V_{\rm n}$ 为法向速度，$T$ 为单位切向量，$k$ 为曲率。则

$$
 \partial_t\ell(t,x)
 =\langle T,V\rangle(t,x)-\langle T,V\rangle(t,0)
   -\int_0^x k V_{\rm n}|X_y|\,dy.
$$

在时间段的两端，导数取相应的单侧导数。证明只用位置的空间导数和速度的连续性，不要求交换时间和空间求导。

## 两个时刻的精确恒等式

[`meanAxis_diff`](../../Migration/Carrier/ArcGauge/TwoSliceFormula.lean) 对两个时间切片在同一位置的切向量 $p,q$ 使用

$$
 |p|-|q|=\left\langle \frac{p+q}{|p|+|q|},p-q\right\rangle.
$$

即使两向量反向，这个公式依然适用。对空间做一次分部积分，就能把导数从位置差移到上式的分式上。把位置差写成时间差乘以速度的区间平均，所得差商在两个时刻重合时仍连续。令两个时刻趋于一致便得到子弧长公式。

## 整圈与弧长坐标

[`full_length`](../../Migration/Carrier/ArcGauge/ArclengthRate.lean) 证明在整圈上，两个切向边界项因周期性抵消。归一化总长度 $\lambda(t)=\ell(t,2\pi)/(2\pi)$ 满足

$$
 \lambda'(t)=-\frac1{2\pi}\int_0^{2\pi} k V_{\rm n}|X_x|\,dx .
$$

对于已拼接的自由运动，该式在两个接缝也成立。`coordinate_time` 还给出归一化弧长坐标 $\ell/\lambda$ 在每一段内及其边界的时间导数。

## 接续证明

[等速运动与连续速度](../BalancedMotion/README.zh.md)消去旧参数带来的切向跳跃，并保留每个时刻的像集。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.ArcGauge.ArclengthRateAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 819 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/ArcGauge/ArclengthRateAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.ArcGauge` 中 81 个声明，其中 65 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
