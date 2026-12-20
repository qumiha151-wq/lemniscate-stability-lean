# 按绕行圈数划分第二个参数

固定绝对转数 $N>0$，一整条曲线含 $M$ 个完整波，波的快相位长度为 $P$。设 $\gcd(N,M)=1$，令 $Q=MP/N$。

对每个 $0\le k<N$，把第二个参数相对于参考零点的相位放在半开区间

$$[kQ-Q/2,\ kQ+Q/2).$$

这些区间给出一整个周期。取 $l=\lceil kM/N\rceil$，把第二支的参数反向记为 $y=lP-\text{相位}$。相应区间的左端开、右端闭。[`slot_iff`](../../SolitonClassification/Counting/TurnStrips.lean) 核对了这个端点约定。

## 余数决定标签

[`exact_advance`](../../SolitonClassification/Counting/RoundedTurn.lean) 给出 $Nl=kM+r$。当 $0<k<N$ 时，$0<r<N$，对应的候选交点标签是 $r/N$。

* [`residue_inj`](../../SolitonClassification/Counting/DistinctLabels.lean) 证明不同的 $k$ 给出不同余数。即使取有限参数，只要 $|N\lambda(x)-r|<1/2$，仍能唯一恢复 $r$。
* 若 $2r=N$，则 $2k=N$ 且 $2l=M+1$。[`Turns.half_closes`](../../SolitonClassification/Counting/RoundedClosure.lean) 核对了相切例外所需的两次返回关系。
* [`Visit.compact`](../../SolitonClassification/Counting/StripOffsets.lean) 用[长偏移估计](../LongOffsets/README.zh.md)证明每列相交参数都能选出两坐标同时收敛的子列，包含第零区间。

这里建立区间划分、闭合关系和紧性，下一步是逐区间排除遗漏交点。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Counting.StripLimitsAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1597 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Counting/StripLimitsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Sheets.Counting` 中 240 个声明，其中 167 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
