# 切换时刻的整圈展开与正平均增益

设 $d_1$ 为由[非零局部包络](../CubicMean/README.zh.md)反射而成的形状，$\psi(x)=\cos x-\cos(2x)$。对于每个正偶数 $n$，[`Family.at_switch`](../../Migration/Carrier/Pulse/SwitchMean.lean) 验证
$$
 y_p(0,q)=\frac{\lambda}{n}\sin q\,d_1(q)\psi(nq)
 +\frac{k_\lambda(q)}n+\frac{T_\lambda(q)}{n^2}.
$$
两个慢函数都光滑，偶对称且关于 $\pi/2$ 对称。`Family.fifth` 和 `Family.trace_size` 对每个固定的 $j\ge 0$ 给出整圈估计
$$
 \left\|\partial_q^j\left(k_\lambda-\tfrac{\lambda^3}6\sin q\,d_1^3\right)\right\|_\infty
 \le C_j|\lambda|^5,\qquad
 \|\partial_q^jT_\lambda\|_\infty\le C'_j|\lambda|.
$$
关键是支撑内折叠映射的导数局部恒为 $1$ 或 $-1$，故任意阶导数的绝对值不变。支撑外各项局部恒为零。

## 正号的来源

记 $m_0=\langle\sin q\,d_1^3\rangle>0$。`Family.mean_remainder` 控制慢函数 $k_\lambda$ 的平均值与 $\lambda^3m_0/6$ 的差。`Family.mean_gain` 给出一个正阈值，阈值以下所有正振幅均满足
$$
 \langle k_\lambda\rangle\ge\lambda^3m_0/12>0 .
$$
这个正号属于切换展开中的慢项。整条闭曲线的位移还需要控制其余项并比较两段演化。

## 接续证明

[快波列各场的时间导数](../FastProfiles/README.zh.md)统一推导快波列所有物理量的各阶时间估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Pulse.SwitchMeanAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 68 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Pulse/SwitchMeanAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Pulse` 中 184 个声明，其中 133 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
