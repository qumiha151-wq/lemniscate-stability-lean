# 不同圈的位移与相反相位

设一条闭曲线上有 $M$ 个整波。每次前进 $m$ 波，并扣除相应的整圈角度。若重复 $D$ 次恰好走过 $\ell$ 个几何周期再多出 $r$ 波，就有 $Dm=\ell M+r$。

## 两条取样公式

- [`Passage.fraction`](../../SolitonClassification/Sheets/ExcessWaves.lean) 证明，在相应的返回极限和幺幂导数条件下，单次位移乘 $A^2$ 后趋于整波平均速度的 $r/D$ 倍。
- 对奇数 $M$，取 $m=(M+1)/2$，就得到 $D=2,\ell=r=1$。从同一零点开始，一段走半波，另一段走 $m$ 波，两者相隔半个几何周期。[`Passage.gap`](../../SolitonClassification/Sheets/OppositeSamples.lean) 证明，在扣除角度增量后，两者的状态差乘 $A^4$ 趋于[两种半波的局部响应之差](../TwoLaunches/README.zh.md)的一半。

## 从起点传到别处

[`Passage.commute`](../../SolitonClassification/Sheets/CommuteWaves.lean) 证明同一长段与任意固定波数的短段交换次序后，取样状态相同。[`Closes.remove`](../../SolitonClassification/Sheets/RepeatedLaps.lean) 在真实曲线上扣除完整的几何周期及其转角。[`Passage.transported_gap`](../../SolitonClassification/Sheets/ArbitraryStart.lean) 把二阶结论传到另一个长段的终点。

这些命题要求起点是曲率零点，极限应力为正，且长段满足相应返回条件。[`return_passage`](../../SolitonClassification/Sheets/ReturnPassage.lean) 在极限椭圆走过整数个半圈时给出所需的返回映射。这里尚未由这些公式推出自交点总数。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Sheets.OppositeWavesAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1488 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Sheets/OppositeWavesAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Sheets` 中 283 个声明，其中 186 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
