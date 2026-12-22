# 线性方程的周期函数解

[`interior_equation`](../../Migration/Carrier/Reconstruction/InteriorResponse.lean) 把[系数右逆的逐点公式](../PointwiseInverse/README.zh.md)用于实际的周期位移 $U,V$。任取加权绝对可和的连续时间系数 $f_q$，在 $a<\tau<b$、任意 $x$ 处有

$$
\mathcal L_n(U,V)(\tau,x)
= \operatorname{Re}\sum_q f_q(\tau)e^{iqx/n}.
$$

这里 $\mathcal L_n$ 取 `Remainders.value` 中的线性表达式。`on_defect` 还把右端具体化为移动近似解的归一化误差，取负方向即可抵消一阶误差。

## 导数和端点

[`SignalRegularity`](../../Migration/Carrier/Reconstruction/SignalRegularity.lean) 在连续时间路径空间内对级数求和，证明所得函数满足原积分恒等式。空间求导由一致可和估计得到。延拓到区间外时固定端点值，所以这里只在开区间内断言时间可导。

[`ActualJets`](../../Migration/Carrier/Reconstruction/ActualJets.lean) 证明 $U$ 的前六阶空间导数与 $V$ 的前四阶空间导数存在，且联合连续。$U_\tau$ 的零到四阶空间导数所对应的混合导数 $\partial_\tau\partial_x^r U$ 和 $V_\tau$ 都有连续的端点迹。`Response.U_periodic` 和 `Response.V_periodic` 给出周期 $2\pi n$。

这里验证的是线性表达式。要在这个正则度下识别几何方程的方向导数，还需验证曲线的四阶微分法则。

## 接续证明

[原法向方程的方向导数右逆](../GeometricInverse/README.zh.md)证明右逆的输出满足全部可微性条件，并沿该方向对原法向误差求导。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Reconstruction.InteriorResponseAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 584 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Reconstruction/InteriorResponseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Reconstruction` 中 110 个声明，其中 78 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
