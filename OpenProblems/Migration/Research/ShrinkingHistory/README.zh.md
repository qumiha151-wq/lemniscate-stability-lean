# 一个有界点就能保证整条相位曲线收缩

[`Interior.shrinking`](../../Migration/Carrier/MaterialPhase/ShrinkingHistory.lean) 设 $\Phi$ 满足[精确材料演化](../MaterialEvolution/README.zh.md)的 `Interior` 假设。只需再假设存在常数 $C$，使得对所有充分负的时刻 $t$，至少有一个角度 $q$ 满足 $|y(t,q)|\le C$。这个角度允许随时间移动。对任何 $\tau<0$，相应物理轨道满足 `NormalFlow.Shrinking`，收缩点为原点。

## 曲长只用守恒量控制

记 $\gamma(t,q)=\cos q+i\,y(t,q)$。由 $D>1/2$、$m=D|\gamma_q|^2$ 和 $(|\gamma_q|-1)^2\ge0$，
$$
 |\gamma_q|\le\tfrac12+m.
$$
将其乘以 $R Q_x$，利用 $pm Q_x=1$，得到
$$
 |Y_x|\le R\left(\tfrac12 Q_x+\frac1p\right).
$$
由 $Q(t,2\pi)-Q(t,0)=2\pi$，直接积分就有
$$
 L(Y)\le R\left(\pi+\frac{2\pi}p\right)\longrightarrow0.
$$
这省去了另行估计全体时刻的斜率上界。取假设中的一点，缩放后它到原点的距离至多 $R(1+C)$。周期曲线其余点到该点的距离至多是曲长。

## 与原有迁移定理衔接

整数圈的逆映射平移律将任意半开材料周期送进一个半开角度周期，因此角度曲线的单射性传给材料曲线。对每个 $t<\tau$，用 $t-1$ 作起点，$t-2$ 和 $\tau/2$ 提供两侧的正则延拓。把 $t\to-\infty$ 通过物理时钟推前，得到[单次切换定理](../SingleSwitch/README.zh.md)所需的简单轨道、曲长极限和位置极限。这里没有要求物理时间趋于负无穷。

角度解的非线性构造及其普通弹性演化的严格分离仍需分别证明。

## 接续证明

[由两个主场恢复全部通量](../AutomaticFlux/README.zh.md)由质量方程与转弯点迹重建通量，减少收缩历史所需的独立假设。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MaterialPhase.ShrinkingHistoryAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1021 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MaterialPhase/ShrinkingHistoryAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MaterialPhase` 中 253 个声明，其中 204 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
