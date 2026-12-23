# 内部波列的存在性与切换高度

[`Patch.interior_pulse`](../../Migration/Carrier/WaveFlow/InteriorPulse.lean) 从光滑振幅形状 $d_1$ 和任意避开 $\sin q=0$ 的紧集 $K$ 出发，构造内部波列。`extend_scale` 在 $K$ 的邻域内保留 $\beta=\cos q/\sin q$，并将它光滑延拓到整条实轴。

## 同一组波列上的结论

- `Interior.residuals` 用同一个 $\varepsilon>0$ 和同一个常数控制[式（4.6）](../IntegratedMass/README.zh.md)的两个误差，适用于 $|\lambda|\le\varepsilon$、$n\ge1$ 和 $q\in K$。同时给出角导数、中间方程、密度正性和积分收敛性。
- `Interior.at_switch` 给出式（4.7）。记 $\psi(\theta)=\cos\theta-\cos(2\theta)$，则
$$
 y_p(0,q)=\frac{\lambda}{n}\sin q\,d_1(q)\psi(nq)
       +\frac{k(q)}n+\frac{Y_1(0,q)}{n^2}.
$$
- [`firstTrace_size`](../../Migration/Carrier/WaveFlow/SwitchGain.lean) 证明 $Y_1(0,q)$ 与快变量无关，任意固定阶慢变量导数均为 $O(|\lambda|)$。当 $d_1=d_1'=0$ 时，`vanish` 给出整段过去的高度和密度扰动均为零。
- `Interior.gain_bound` 对每个 $j\ge0$ 给出
$$
 \sup_{q\in K}
 \left|\partial_q^j\left(k(q)-\frac{\lambda^3}{6}\sin q\,d_1(q)^3\right)\right|
 \le C_j|\lambda|^5
$$
（逐点界也适用于空集）。

## 为何只需一次中值估计

相位解的零模是 $a^3$ 乘以一个关于 $a^2$ 的解析函数，其在零点的值为 $1/6$。[`scaled_eq` 和 `fifth_bound`](../../Migration/Carrier/WaveFlow/SwitchGain.lean) 先提出 $\lambda^3$，再以 $z=\lambda^2$ 为独立参数。余下的函数在 $z=0$ 恒为零，对 $q$ 求任意固定阶导数后仍然如此。沿 $z$ 作一次中值估计便得到额外的 $|\lambda|^2$。

本页只涉及远离转弯点的波列。它没有假定已经构造出完整的简单闭曲线相位。

## 接续证明

[混合导数交换与负时间衰减](../DecayingTerms/README.zh.md)用两次一元中值估计交换导数，验证非线性运算下的衰减和连续性。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WaveFlow.InteriorPulseAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 53 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WaveFlow/InteriorPulseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WaveFlow` 中 1241 个声明，其中 947 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
