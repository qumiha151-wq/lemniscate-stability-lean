# 实际初始曲线的两个加权积分

[`outline`](../../Migration/Carrier/WeightedOval/InitialOutline.lean)把实际匹配得到的初值写成

`γ(q)=N(cos q,f(q))`，其中 `f=z+P+L+g`。

这里 `Nz>5δ³⁷` 是竖直平移，`L` 是[端部抬升](../InitialScales/README.zh.md)，`g` 是带非线性修正的奇频带余项。波形 `P` 包括精确增益的一半和快速振荡两项，振幅 `λ=δ¹²`。

## 波形与曲率

[`Profiles.slope_error` 和 `Profiles.second`](../../Migration/Carrier/WeightedOval/PacketEstimates.lean)证明

* `|P′(q)−λ sin q · A(q) · ψ′(Nq)|≤3C/N`；
* `|P″(q)|≤6C²Nλ`。

`A` 是带符号的包络，`ψ` 是两个余弦之差。所有常数在选取频率前固定。包络支集远离正弦零点，故第二式可改进为 `6C³Nλ sin²q`。支集外的波形在邻域内恒为零。

[`Outline.bounds` 和 `Outline.weighted`](../../Migration/Carrier/WeightedOval/InitialOutline.lean)把实际初值代入中段、端部两个条件。对于任意虚部非正的点，在逆长度尺度 `δ⁴` 上，加权弯曲能量至多为 `δ¹⁸`，局部长度乘 `δ⁵` 至多为一。

## 剩余的局部比较

[`Outline.outside`](../../Migration/Carrier/WeightedOval/InitialOutline.lean)证明，与下半平面观察圆盘相交的部分一定满足 `|sin q|>ρ`。圆盘内任意两点的水平距离至多为 `4δ⁻⁴`。

[`Models` 和 `Outline.ready`](../../Migration/Carrier/WeightedOval/InitialOutline.lean)将余下任务写成区间上的图比较。每个区间只需选取一个精确解，同时控制初始高度及一阶导数残差，并证明终时的正下界。导数残差带有因子 `|sin q|`，因此归一化成单位切向量的误差时不会发散。

## 接续证明

[初始简单曲线的自由迁移](../EmbeddedMigration/README.zh.md)构造每个区间上的精确解，得到全曲线迁移和任意投影间隔。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WeightedOval.InitialOutlineAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1597 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WeightedOval/InitialOutlineAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WeightedOval` 中 318 个声明，其中 248 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
