# 从解算子到曲线导数和倒数

[`Size.graded`](../../Migration/Carrier/TraceSpace/GradedJets.lean) 将[变系数线性估计](../StrongInverse/README.zh.md)转为[乘积估计](../GradedEmbeddingLaw/README.zh.md)的输入。设 $L\ge1$、$R>0$，且

$$
A_1(u)\le A,\qquad J_{1,R}(\partial_x^k u)\le L^{k-4}M,\quad 0\le k\le4.
$$

那么 $\partial_x^{i+1}u$ 对 $0\le i\le3$ 均有 $i$ 阶展开，四个展开的上界统一为 $A+64M$。对线性解算子本身和它作用在两份数据上所得解的差，`StrongSolve.size` 与 `StrongSolve.change` 分别验证上述假设。

## 常数从哪里来

每个频率 $\xi=m/N$ 取同一个尺度 $w=2\max(L,|\xi|)$，有 $w^4\le16(L^4+|\xi|^4)$。把这个式子分别用于积分范数和除以 $R$ 的上确界范数，每次只用零阶和四阶两端，故总计 $16\times4=64$。这里没有随 $R$ 增长的损失。

## 斜率倒数

[`Graded.perturb`](../../Migration/Carrier/TraceSpace/GradedReciprocal.lean) 假定背景斜率 $f$ 处处非零，$A_4(1/f)\le K$。若斜率变化 $g-f$ 的零阶展开上界为 $\delta$，且 $16\delta K\le1/2$，则 $g$ 也处处非零，$1/g-1/f$ 的零阶展开上界为 $2\delta K^2$。

证明直接把几何级数写成可求和的展开，保留每一项的频率尺度。`Graded.divisor_change` 进一步控制两条扰动曲线的倒数之差，允许对差值施加时间权重。

这组定理处理导数与分母。完整非线性方程还需把这些估计组合到主项、曲率项和切向项。

## 接续证明

[非线性余项的临界估计](../CriticalBound/README.zh.md)证明曲率、切向、惩罚和四阶主项的完整差值估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TraceSpace.GradedJetsAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 794 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TraceSpace/GradedJetsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TraceSpace` 中 210 个声明，其中 152 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
