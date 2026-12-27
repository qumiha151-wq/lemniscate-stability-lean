# 曲率、曲率梯度和切向量上的力项测试

[长弦目录](../LongChords/README.zh.md) · [原稿第 4 节](../LongChords/MacroscopicPhase.md) · [应力权重](../../LengthGrowth/LongChords/StressWeights.lean)

把每个材料点标为 $z=(u,p,T)$，令 $N=iT$、$W=(u^2/2)T+pN$。下列论证沿用原稿非零应力环带和光滑初端假设。

1. [`ForceObservables`](../../LengthGrowth/LongChords/ForceObservables.lean) 给出所有标记所在的紧集，证明标记应力等于归一化几何应力。用力的平方耗散控制带权绝对值积分，得到含 $\sqrt{\alpha_j}$ 的一致估计。
2. [`AngularCancellation`](../../LengthGrowth/LongChords/AngularCancellation.lean) 定义 `Vanish`。对任一连续周期空间测试和任一可测时间集合，力乘标记函数的积分趋于零。`angular` 将三次曲率恒等式的消去项送入此类。
3. [`UniformTests`](../../LengthGrowth/LongChords/UniformTests.lean) 证明这类连续函数对实线性组合和标记紧集上的一致逼近封闭。
4. [`StressWeights`](../../LengthGrowth/LongChords/StressWeights.lean) 先在每个有限频率上用 `recover` 复原材料点的应力，再用 [自适应测试](../PeriodicTests/README.zh.md) 证明 `Vanish.weight`。若 $\theta$ 一致连续且 $|\theta|\le1$，可乘上 $\theta(W)$ 而保持相消。逐点估计的平方保留 $\alpha_j$ 因子，故不需要假设时钟速度有统一正下界。

该步骤处理式 (9) 中随应力选取测试的合法性。角度算子的近似解另见[平移分量](../TranslationProjection/README.zh.md)。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.StressWeightsAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 260 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/StressWeightsAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 2900 个声明，其中 2034 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
