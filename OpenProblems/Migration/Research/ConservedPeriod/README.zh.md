# 材料周期为什么与时间无关

[`Interior.anti_t` 和 `Interior.period`](../../Migration/Carrier/MaterialPhase/ConservedPeriod.lean) 设角度方程在开半轴 $t<0$ 上有光滑的高度、应变和通量，并具有前面证明的正质量与转弯正则性。应变、通量和位置对角度为 $2\pi$ 周期。记
$$
 F(t,q)=\int_0^q m(t,x)\,dx.
$$
则
$$
 F_t(t,q)=I(t,q)-I(t,0),\qquad
 F(t,q+2\pi)-F(t,q)=F(-1,2\pi).
$$

## 一个常数适用于整个开半轴

为证明积分的光滑性，先令 $t=-\exp r$，从而可以在整条实线上应用带参数积分定理，再用 $r=\log(-t)$ 变回原变量。这里只有开半轴上的光滑性假设，没有把有限阶端点正则性当成无限阶正则性。

由于 $F_q=m$，混合导数对称性和 $m_t=I_q$ 给出 $\partial_q(F_t-I)=0$。在 $q=0$ 处代入 $F(t,0)=0$ 即得第一式。由通量周期性知整周期差的时间导数为零，再由质量的空间周期性得到第二式。这确定了[材料时间因子](../MaterialRate/README.zh.md)中允许使用的同一个归一化常数。

## 接续证明

[单调材料标签和整周期逆映射](../MaterialLabels/README.zh.md)构造严格单调且满射的材料标签，证明它和逆映射每周期都前进 2π。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MaterialPhase.ConservedPeriodAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 165 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MaterialPhase/ConservedPeriodAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MaterialPhase` 中 153 个声明，其中 123 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
