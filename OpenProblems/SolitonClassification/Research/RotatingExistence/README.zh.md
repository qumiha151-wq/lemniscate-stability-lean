# 旋转系数趋于零的闭合膨胀解

[`rotating` 和 `Box.trips`](../../SolitonClassification/Spiral/RotatingExistence.lean) · [旋转解的分步证明](../RotatingFamily/README.zh.md)

**存在性**　取膨胀系数为 1。对任意 `ε>0`，存在旋转系数满足 `0<b<ε` 的光滑闭合自由弹性膨胀解。它以最小正周期参数化，总转数为零，关于膨胀中心中心对称，起点和半周期处都是中心拐点。曲线像与其任意反向相似像只有有限个公共点。

## 为什么四个条件能同时成立

1. [参数盒](../../SolitonClassification/Spiral/ClosingBlock.lean)的四个坐标是初始曲率斜率、缩放后的旋转参数 `B=bR²`、出发尺度 `R` 和终端慢时间 `τ`。先把 `R` 的下界 `U` 选得足够大，使上一步的符号在整个盒上适用。
2. 首次出发条件在斜率方向给出分离。只在满足出发条件的集合上，需要同时连续地读取两个位置投影和实相位。这里无需假设给定其他参数时出发斜率唯一，或能选到随参数连续的斜率。
3. 令 `P` 为振子周期。由于 `0<c<φ/R⁶<C`，当 `n` 足够大时可以取 `V≥U`，使

$$ CU^6\le(n+1)P/2\le cV^6. $$

   因而在 `R=U,V` 两面上，相位误差异号。另两对符号来自旋转参数和终端时间。由[多参数射击](../../SolitonClassification/Spiral/ShootingDeparture.lean)，每个充分大的整数 `n` 都给出一次中心拐点回返。

4. 当 `n→∞` 时，回返弧的 `R` 必趋于无穷，而 `B` 在固定的正区间，故 `b→0⁺`。由[最小回返原理](../RotatingReturn/README.zh.md)截取最小正周期，不改变旋转系数。

最后一步允许在目标时刻之前还有中心拐点。仅凭这个存在性定理，还不能认定目标回返就是首次回返，也不能据此把 `2(n+1)` 作为原始闭曲线的拐点数。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Spiral.RotatingExistenceAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1500 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Spiral/RotatingExistenceAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Spiral` 中 1227 个声明，其中 922 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
