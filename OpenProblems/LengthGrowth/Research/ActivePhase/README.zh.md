# 共同子列和活跃时刻的相位

[原稿第 3 节](../LongChords/MacroscopicPhase.md) · [绕数论证](../LongChords/PhaseCoordinates.md) · [实际流](../PhysicalWinding/README.zh.md) · [Lean 证明](../../LengthGrowth/LongChords/ActivePhase.lean)

给定同一时间段上的光滑闭曲线自由弹性流，设 $K_j\to\infty$ 且归一化长度和应力模均在 $[c,M]$。下界可取 $0<c\le1$。

[`prepare`](../../LengthGrowth/LongChords/ActualSequence.lean) 去掉有限前缀。[`select`](../../LengthGrowth/LongChords/CommonProfile.lean) 依次提取绕数、时间、能量和两个位置分量的共同子列，得到 `Profile`。其中
$$
 b\varepsilon_j n_j P_0\longrightarrow \mathcal P>0 .
$$
位置在一个周期及其延拓上联合一致收敛，极限对空间变量是 Lipschitz 的。`Profile.positive_mass` 给出极限能量的正下界。

## 三种时间量词

- `Profile.moving` 适用于任意 $\tau_j\to\tau$ 且各切片的归一化瞬时耗散有公共上界的情形。结合[端点相位](../EndpointPhase/README.zh.md)，有限曲线的几何相位乘以 $b$ 趋于 $\mathcal P$，同时极限位置满足
$$
 \int_0^1\sqrt{m(\tau)|X_y(y,\tau)|}\,dy=\mathcal P .
$$
- `Profile.active_phase` 适用于 $\limsup_j\alpha_j(\tau)>0$ 的每个时刻。证明从原子列中再选出钟速有正下界的子列，因而可用上一条等式。
- `Profile.phase_ae` 适用于极限物理时钟导数为正的几乎处处。这一步使用[钟速弱收敛](../ActiveTimes/README.zh.md)。

`Profile.recovery` 对同一子列给出两分量的加权强应力恢复。上述等式本身没有为钟速为零且耗散无界的异常时刻指定相位值。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ActivePhaseAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 244 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ActivePhaseAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 2361 个声明，其中 1670 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
