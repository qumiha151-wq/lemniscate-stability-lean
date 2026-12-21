# 第 13 节的初始无自交判据

设 $Y_i$ 为一族正则、简单的 $2\pi$ 周期曲线，$Z_i=Y_i'$。指标集紧，位置和导数对指标与空间参数联合连续。例如指标可以取紧时间区间。记平稳波为 $\gamma$，其切向量为 $T$，平均水平速度为 $b>0$。

[`Chord.Family.choices`](../../Migration/Carrier/StableEmbedding.lean) 证明，对每个固定的 $C\ge0$，可选 $\delta_0>0$、$N_0>0$ 和 $q>0$。若 $0\le\delta\le\delta_0$，$N\ge N_0$，可微曲线 $X$ 周期为 $2\pi N$ 且

$$
 |X(x)-NbY_i(x/N)|\le C,\qquad
 |X'(x)-Z_i(x/N)T(x)|\le C(\delta+1/N),
$$

则对所有 $x$ 和 $0\le h\le\pi N$ 都有

$$
 |X(x+h)-X(x)|\ge qh.
$$

因此每个半开周期上 $X$ 都单射，且 $|X'|\ge q$。结论在整个指标集上一致。将曲线换为另一条同周期可微曲线，若导数的最大误差为 $\eta<q$，则仍有下界 $(q-\eta)h$，适用于向后选取附近的光滑初始时刻。

## 局部和整体分别用什么信息

由[紧性与导数的一致连续性](../../Migration/Carrier/ChordFamily.lean)，每条相位曲线的速度至少是某个 $z>0$，弦长至少为 $mh$，其中 $0\le h\le\pi$。短弦在起点用导数近似，其他弦在紧集上取正最小值。[同一论证](../../Migration/Carrier/ChordLower.lean)给出平稳波在每个固定范围 $0\le h\le D$ 上的弦长下界 $m_D h$。这里只需知道平稳波位置单射、切向量周期且弦向量对起点周期。

取 $D=(4C+1)/(bm)$。当 $h\ge D$，[位置估计](../../Migration/Carrier/LongChords.lean)给出弦长至少为 $bmh-2C\ge bmh/2$。当 $h\le D$，[固定起点的慢切向量](../../Migration/Carrier/ShortChords.lean)，将导数误差与慢切向量在距离 $D/N$ 上的变化各控制在 $zm_D/4$ 内，弦长就至少是 $zm_Dh/2$。

这里先按位置误差确定 $D$，再选择允许的导数误差。判据使用给定的两项逼近估计。真实演化是否满足这两项估计仍需在长时间构造中证明。

## 接续证明

[宏观初始长度与弯曲能量](../InitialScaling/README.zh.md)给出精确的能量增长系数和长度极限。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.PhaseEmbeddingAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 115 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/PhaseEmbeddingAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier` 中 1230 个声明，其中 947 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
