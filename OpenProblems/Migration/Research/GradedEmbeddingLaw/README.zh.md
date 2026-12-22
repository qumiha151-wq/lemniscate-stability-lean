# 高频相消时仍有效的乘积估计

放大后的曲线可以有小斜率误差和很大的高阶导数。如果每一项都先取高阶导数的时间上确界，乘积估计就很难反映高频的快速衰减。这里先保留每一项的频率上界，到最后一步再合并同频项。

## 两种时间范数共用一个解

沿用[线性估计](../StrongInverse/README.zh.md)中的记号。给定 $R>0$，令

$$
J_{j,R}(f)=\max\{I_j(f),A_j(f)/R\}.
$$

[`Compresses.solve`](../../Migration/Carrier/TraceSpace/JointContraction.lean) 证明在这个范数的闭球上，压缩常数至多 $1/2$ 且原点的像落在半径一半以内的映射有不动点。两种系数序列必须来自同一条连续时间路径，这个相容条件给出完备空间中的闭集。

## 乘积如何估计

[`Atom`](../../Migration/Carrier/TraceSpace/TimeAtoms.lean) 给频率 $m/N$ 的一项 $x(t)$ 分配尺度 $w\ge\max(L,1+|m/N|)$ 和非负数 $c$。称其阶数为 $i$，如果

$$
\max\{\|x\|_\infty,w^4\|x\|_1,w^4\|x\|_\infty/R\}
\le w^i c.
$$

[`Graded`](../../Migration/Carrier/TraceSpace/GradedProducts.lean) 允许重复频率，用 $\sum c$ 控制整个展开。若两组展开的阶数为 $i,j$，总量分别至多为 $A,B$，则

* `Graded.product` 给出乘积的阶数 $i+j$ 和上界 $16AB$。新尺度取两者最大值的两倍。让尺度较大的那一项提供四阶积分估计，另一项只用零阶上确界。常数 $16=2^4$ 与频率、周期和 $R$ 无关。
* `Graded.smooth` 说明乘以 $A_4$ 范数至多为 $B$ 的光滑背景，阶数不变，上界为 $AB$。
* [`Graded.joint` 与 `Graded.trace`](../../Migration/Carrier/TraceSpace/GradedEmbeddingLaw.lean) 把同频项重新合并。零阶展开给出 $A_0(f)\le A$。阶数至多三时有 $J_{1,R}(f)\le A$，至多二且 $L>0$ 时进一步有 $J_{1,R}(f)\le A/L$。

这些是一般乘积与不动点定理。要应用到曲线，还需验证解的各阶导数和斜率倒数具有这样的展开。

## 接续证明

[曲线导数和倒数](../GradedJets/README.zh.md)证明四个导数共用同一上界，并控制扰动曲线的斜率倒数。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TraceSpace.GradedEmbeddingLawAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 792 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TraceSpace/GradedEmbeddingLawAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TraceSpace` 中 166 个声明，其中 119 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
