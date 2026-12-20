# 相反相位的二阶中点公式

设短步映射 $J$ 前进一整波。长步映射 $G$ 满足 $G^2x=Jx$，并在 $x,Jx$ 上与 $J$ 交换。这个关系来自奇数个波的闭合轨道。例如一周期有 $M$ 个波时，走两次 $(M+1)/2$ 波等于多走一整波。

用 $c$ 放大一阶位移。设 $c(Jx-x)\to v$，短步的一阶变化由线性映射 $L$ 给出。若 $x,Gx$ 有相同极限，长步的线性部分 $A$ 为幺幂映射，且长、短步满足 [`Quadratic`](../../SolitonClassification/Cycles/SecondTransport.lean) 和 [`Pulse`](../../SolitonClassification/Cycles/LocalIncrement.lean)，则

$$c(Gx-x)\longrightarrow v/2,\qquad
c^2\left(Gx-\tfrac12(x+Jx)\right)\longrightarrow -\tfrac18 Lv.$$

[`half_lead`](../../SolitonClassification/Cycles/HalfStep.lean) 和 [`half_offset`](../../SolitonClassification/Cycles/HalfAcceleration.lean) 给出这两个极限。所有映射和样本都可随序列变化。

## 如何消去长步的二阶导数

1. 对 $x,Jx,J^2x$ 做二阶差分。长步只把这组三点移到从 $Gx$ 出发的另三点，因此差分极限仍为 $Lv$。由此得到 $A(Lv)+B(v,v)=Lv$。
2. 对 $x,Gx,Jx$ 做同样的计算。此时方向减半，二次项变为上式的四分之一。用 $I+A$ 的单射性恢复原二阶差分，得到 $Lv/4$。
3. [`transported_offset`](../../SolitonClassification/Cycles/OffsetTransfer.lean) 证明若换起点的映射保持相邻波对应关系，二阶公式也随之传递。

这个计算只需要长步的二阶正则性。[`endpoint_quadratic`](../../SolitonClassification/Cycles/SecondTransport.lean) 从带参数的光滑端点映射推出所需条件。将公式用于具体曲线还需核实周期关系、短步极限以及纵向分量的非零性。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Cycles.HalfWaveAudit`。本组 12 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1439 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Cycles/HalfWaveAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete` 中 116 个声明，其中 80 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
