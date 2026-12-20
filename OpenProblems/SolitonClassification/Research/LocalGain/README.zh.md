# 换向段上的局部增长

[`gain_exists`](../../SolitonClassification/Ray/NetGrowth.lean) 直接研究物理弧长下的方程，给出一个与局部频率无关的单步增长估计。

## 定理

记 $D=-S\cdot X=vF-k^2G/2$。由[支撑方程](../../SolitonClassification/Ray/ProjectedStress.lean)有

$$
D'=F^2-k^2/2 .
$$

给定 $\alpha>0$，存在 $0<c\le\alpha$。取 $N,r>0$，$N\le r^3$、$Nr\ge1$，并假设 $|S(s)|\le r^2$。若在 $[s,s+1/r]$ 上有

$$
N/2\le |X|\le2N,\qquad |S|\le cN^2
$$

且 $|k(s)|/r>\alpha$ 或 $|v(s)|/r^2>\alpha$，则

$$
D(s+1/r)-D(s)\ge 2cN^2/r .
$$

## 法向支撑量为何能检测到弯曲

以 $u=r(t-s)$ 为自变量，令 $K=k/r,\ V=v/r^2,\ P=-F/N,\ Q=G/N$。在单位区间上有 $K'=V,\ P'=-KQ$，且 $P^2+Q^2\ge1/4$。

[`observation`](../../SolitonClassification/Ray/NormalObservation.lean) 证明，只要起点的 $|K|$ 或 $|V|$ 大于给定阈值，任何导数支配 $P^2$ 的函数都必须有统一的正增量。核心是[短区间导数估计](../../SolitonClassification/Ray/ShortProbe.lean)及其[双侧版本](../../SolitonClassification/Ray/SmallPrimitive.lean)。

1. 若总增量足够小，由 $(P^2)'$ 有界，$P$ 在前四分之三区间上一致很小。
2. 再由 $P''$ 有界可知 $P'$ 在前半段很小。因为 $|Q|$ 有正下界，$K$ 也很小。
3. 由 $V'$ 有界和 $K'=V$ 得到 $V(0)$ 很小，这与起点条件矛盾。

[归一化区间](../../SolitonClassification/Ray/StressStep.lean)上的[方程](../../SolitonClassification/Ray/SampleRates.lean)给出了[三项导数的统一界](../../SolitonClassification/Ray/ScaledObservation.lean)。取原函数 $rD/N^2+cu$，其导数至少为 $P^2$。把 $c$ 选得足够小，减回 $cu$ 后仍保留上述正增量。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Ray.LocalGainAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 94 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Ray/LocalGainAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 644 个声明，其中 440 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
