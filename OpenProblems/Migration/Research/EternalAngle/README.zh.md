# 带周期位移的单胞怎样延拓到所有正时间

[`Basin.global` 与 `Eternal.unique`](../../Migration/Carrier/AffineCell/EternalAngle.lean) 给出全局角度解及其正时间唯一性。输入是光滑的 $2\pi$ 周期实角度 $f$ 和常速度 $r>0$。一个周期的位移为正实数 $P$，且
$$
 \operatorname{osc} f < \pi,\qquad P E_0 < \mathcal B(\pi),\qquad
 E_0=\frac{1}{2r}\int_0^{2\pi}f_x^2\,dx .
$$
$\mathcal B$ 是[单胞角度屏障](../../Migration/Carrier/BarrierProfile.lean)。这里不需要先给出一条全局演化，也不需要假设曲线闭合。

## 先在有限时间上作估计

[`Cap.bounds`](../../Migration/Carrier/AffineCell/TrappedAngle.lean) 把等速角度解还原成每个时刻的几何数据。守恒的水平位移给出长度下界。将观察时刻限制在已有的时间段内，再应用屏障不等式，得到同一个 $D<\pi$ 对所有延拓都有效，其中 $\mathcal B(D)=PE_0$。
$$
 \operatorname{osc}\theta\le D,\qquad P\le 2\pi\rho\le P/\cos(D/2).
$$
这里 $\rho$ 是当时的常速度。以 $s$ 记方程时间、$t$ 记物理时间，$dt/ds=\rho^4$。`Cap.exp_bound` 给出
$$
 E(s)\le E_0 \exp\!\left(-\frac{512\cos^6(D/2)}{P^4}t(s)\right).
$$

## 延拓和时间反演

`Cap.jets` 控制角度的一阶与二阶导数的平方积分。`Cap.restart` 结合频谱估计，在给定有限时限内给出统一的正延拓步长。`Cap.reach` 用有限次延拓越过任意目标时刻。由角度解的唯一性，这些有限段在交集上相同。`glue` 将它们拼成一条轨道，并逐阶保留空间导数的联合连续性。

`physicalTime` 用长度下界证明物理时间也趋向无穷。`inverse_rate` 证明逆时间的导数是 $\rho^{-4}$。为表述零点处的双侧导数，物理时钟在负半轴按初始斜率线性延伸。

这一步解决角度方程的全局存在与衰减。要用于单胞释放，还需还原平面运动、对接原始参数并验证松弛所需的导数估计。

## 接续证明

[从周期角度解还原单胞运动](../PlaneMotion/README.zh.md)证明还原后的平面曲线保留非零周期位移，且满足自由弹性流的法向方程。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.AffineCell.EternalAngleAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 506 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/AffineCell/EternalAngleAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.AffineCell` 中 84 个声明，其中 64 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
