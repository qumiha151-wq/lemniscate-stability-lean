# 时间方程的两个有界逆

[`past` 与 `future`](../../Migration/Carrier/WaveFlow/PathResolvers.lean) 把有界连续路径 $f:\mathbb R\to\mathbb C$ 送到有界连续路径。对 $a>0$ 和 $t\ge0$，
$$
 P(t)=e^{-at}\int_0^t e^{as}f(s)\,ds,\qquad
 F(t)=e^{at}\int_t^\infty e^{-as}f(s)\,ds .
$$
两者都是连续实线性算子，算子范数至多为 $1/a$。负时间将 $P$ 延拓为零，$F$ 仍由尾积分给出。

- `past_zero`、`past_deriv` 给出 $P(0)=0$ 和 $P'=f-aP$，导数结论用于 $t>0$。
- `future_deriv` 对全部实数时间给出 $F'=aF-f$。`future_value` 把初始值写成整个正半轴上的积分。

这里的 $1/a$ 可抵消傅里叶乘子中的高频增长。应用到具体演化方程时还需要处理时间权重和零频。

## 接续证明

[三种线性演化的共同解算子](../LinearWaves/README.zh.md)把两种积分按频率组合，证明方程、导数估计和初始平移。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WaveFlow.PathResolversAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 17 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WaveFlow/PathResolversAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WaveFlow` 中 122 个声明，其中 104 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
