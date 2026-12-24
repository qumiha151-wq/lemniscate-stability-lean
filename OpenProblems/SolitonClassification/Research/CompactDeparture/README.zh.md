# 初始斜率的选择与紧区间正性

[`Far.slope_limit`](../../SolitonClassification/Spiral/InitialSlope.lean) · [`Far.compact_positive`](../../SolitonClassification/Spiral/CompactDeparture.lean) · [旋转解的分步证明](../RotatingFamily/README.zh.md)

取任意出发弧序列，满足 `R→∞` 和 `bR²→B>0`。对每个固定的 `T≥0`，当编号足够大时，`k'(0)>0` 且 `k(s)>0` 对所有 `0<s≤T` 成立。

## 斜率如何确定

设 `c=k'(0)`，`h` 为[四次指数权重的正弦积分](../SlopeComparison/README.zh.md)。出发段估计先给出 `|c|=O(b)`。因而在每个固定弧长区间上，`|k|` 与 `|G−s|` 也都为 `O(b)`。

如果 `|c/b−h'(0)|≥ε`，则在任意固定的 `T=r³` 处，上一节的微分不等式对足够大的编号给出

$$ |k(T)/b-h(T)|\ge \varepsilon r^3/2 . $$

另一方面，[`Far.tip`](../../SolitonClassification/Spiral/InitialSlope.lean) 给出 `|k(r³)/b|≤Cr`，其中 `C` 与选定的固定半径 `r` 无关，且 `h` 全局有界。先取 `r` 足够大，再让编号增大，两式矛盾。所以 `c/b→h'(0)>0`。

## 区间上的正性

把 `b` 作为常数坐标加入方程后，`(k/b,k'/b,F/b,G)` 满足的系统在 `b=0` 仍是多项式系统。解对初值的连续依赖给出在任意紧区间上的一致收敛，极限为 `(h,h',h'',s)`。这里还需留意 `h(0)=0`。

在固定区间内，最终每一点都满足 `k>0` 或 `k'>0`。由于在曲率零点处只可能严格向上穿越，起点之后不能再有零点。此结论允许固定区间任意大，但没有把它直接套用到随编号增长的区间上。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Spiral.CompactDepartureAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1533 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Spiral/CompactDepartureAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Spiral` 中 1557 个声明，其中 1169 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
