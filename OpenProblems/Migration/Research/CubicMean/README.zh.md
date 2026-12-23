# 对称振幅与正的三阶平均增益

[`Envelope.localized`](../../Migration/Carrier/Pulse/CubicMean.lean) 可在第一象限内任意指定的非退化闭区间上构造光滑振幅 $D$。它在区间外为零，在中心取值一，并在整条实轴上取值于 $[0,1]$。

用 $\phi(q)=\arcsin|\sin q|$ 把每个角度折回第一象限。令
$$
 d_1(q)=\operatorname{sgn}(\sin q)\,D(\phi(q)).
$$
在 $\sin q=0$ 时，第二个因子已在邻域内恒为零。`shape_smooth`、`shape_odd`、`shape_mirror` 和 `periodic` 给出整圈的光滑性、奇对称、关于 $\pi/2$ 的镜面对称和 $2\pi$ 周期性。

## 反射后保留的两项

[`Fold.pulse`](../../Migration/Carrier/Pulse/ReflectedAngle.lean) 证明，对每个偶整数波数 $n\ge0$，有 $\psi(n\phi(q))=\psi(nq)$。因此可以直接反射[内部波列](../InteriorPulse/README.zh.md)，不需要选择具有特定对称性的隐式解。

`Envelope.mean_pos` 证明
$$
 m_0=\langle\sin q\,d_1(q)^3\rangle>0.
$$
因为被积函数等于 $|\sin q|D(\phi(q))^3$，在整圈非负，在某个开区间内严格为正。这一结论适用于所有满足上述支撑和非零条件的振幅。

## 接续证明

[整圈波形的光滑性、对称性与通量](../CircleSymmetry/README.zh.md)核对反射符号并证明中间方程在全部角度成立。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Pulse.CubicMeanAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 64 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Pulse/CubicMeanAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Pulse` 中 78 个声明，其中 58 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
