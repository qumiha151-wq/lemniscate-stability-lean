# 同一条扰动曲线的弯曲能量和角宽同时下降

对[平稳波](../StationaryWave/README.zh.md)的周期法向扰动 $\gamma_t=\gamma+t vN$，取实际弧长元计算弯曲能量 $E(t)=\tfrac12\int k_t^2\,ds_t$。[一阶和二阶变化](../../Migration/Carrier/BendingHessian.lean)为

$$
 E(0)=C d,\qquad E'(0)=0,\qquad E''(0)=\int_0^{2\pi}vJv.
$$

$C$ 为应力常数，$d$ 为一周期的水平位移。这里 $E''(0)$ 是 $E'$ 在零点的导数。

取[唯一选定的单位负特征函数](../GroundMode/README.zh.md) $\phi$，则 $E''(0)$ 正好等于它的负特征值。[`Jet.ground_perturbation`](../../Migration/Carrier/EnergySide.lean) 证明对所有充分小的正参数，**同一条曲线**的能量低于 $Cd$，且[角宽](../AngleSide/README.zh.md)小于 $\pi$。它保持周期位移、光滑性和正则性。

## 几何量的求导

写 $\gamma_t'=aT+bN$，其中 $a=1-tkv$，$b=tv'$，速度 $\sigma=\sqrt{a^2+b^2}$。由连续切线角的空间导数得到[精确能量密度](../../Migration/Carrier/GraphCurvature.lean)

$$
 e(t,s)=\frac{D^2}{2\sigma^5},\qquad D=k\sigma^2+ab'-ba'.
$$

[两次参数求导](../../Migration/Carrier/DensityVariation.lean)都在速度严格为正的邻域进行。紧的参数区间与一个周期的乘积上，导数连续有界，因此可以[对积分求导](../../Migration/Carrier/CellVariation.lean)。

## 两个恰好抵消的边界项

记 $p=k'$，下式的撇号表示空间导数。[逐点恒等式](../../Migration/Carrier/HessianFlux.lean)为

$$
 \partial_t e(0,s)=(kv'-pv)',\qquad
 \partial_t^2e(0,s)=vJv+
 \left[v'v''-vv'''+\tfrac32 k^2vv'-3kpv^2\right]'.
$$

周期性消去边界项。这里验证了固定法向方向上的几何变化。要应用于非线性演化，还需控制偏离这个方向的余项。

## 接续证明

[角宽的能量屏障](../EnergyBarrier/README.zh.md)证明显式平稳波恰好取等，并给出统一的角宽和长度上界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.GraphEnergyAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 71 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/GraphEnergyAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier` 中 754 个声明，其中 597 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
