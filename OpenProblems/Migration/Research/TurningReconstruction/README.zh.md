# 从闭曲线到整数转数，再回到平面

[`prepare`](../../Migration/Carrier/Ordinary/TurningData.lean) 的输入只有一条光滑、正则、具有正周期的平面曲线 $\gamma$。结论给出保向的等弧长换参 $L$ 和数据 $(n,r,f)$，使
$$
 (\gamma\circ L)'(x)=r\,e^{i(nx+f(x))},\qquad f(x+2\pi)=f(x).
$$
`turn_lift` 只在一个基点选用复数辐角。沿曲线积分后，单位切向量的周期性保证角度增量是 $2\pi$ 的整数倍。`Prepared.closed` 从导数公式恢复闭合积分。

## 为什么重构后仍然闭合

[`LiftLaw.motion`](../../Migration/Carrier/Ordinary/TurningReconstruction.lean) 从角度和尺度方程恢复位置的时间导数。位置由移动基点和切向量的空间积分确定。若要验证一周位移恒定，只需检查起点、终点的速度相等。

- `velocity_edge` 分别核对切向量、前三阶角度导数和去均值应力的原函数。
- `Pathway.displacement` 证明一周位移守恒，覆盖时间区间的两个端点。`Pathway.closed_curve` 将初始闭合传递至每一时刻。
- `LiftLaw.reconstructed_normal_law` 验证法向速度。以归一化时间计，法向速度是 $-R^4F$，其中 $F=k_{ss}+k^3/2$，$R$ 是等速参数下的速度。物理时间的导数正是 $R^4$。

## 接续证明

[任意转数闭浸入的一条全局自由弹性流](../ClosedCurveFlow/README.zh.md)将归一化解还原到任意长的物理时间。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Ordinary.TurningReconstructionAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 439 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Ordinary/TurningReconstructionAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Ordinary` 中 175 个声明，其中 141 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
