# 长弦估计中的一维变分问题

[目录](../LongChords/README.zh.md) · [长弦原稿](../LongChords/VariationalChords.md) · [存在性](../../LengthGrowth/LongChords/FitExistence.lean) · [接触点](../../LengthGrowth/LongChords/FreeDiscrepancy.lean)

分别考虑曲线在两个坐标轴上的投影。在一个周期上，对实值投影 $f$ 引入
$$
 J(u)=a\int |u'|+\int w(u-f)^2 .
$$
这里 $a>0$，$w$ 是严格正的周期 Lipschitz 权重。记 $z=u-f$。本组验证长弦估计所用的空间变分步骤。

1. [紧性](../../LengthGrowth/LongChords/ArcVariationBox.lean)。在统一有界且斜率受限的函数集合上，点态拓扑下的联合求值连续。总变差等于小步长平均位移的极限，且控制每个正步长的平均位移，因而下半连续。
2. [去掉限制](../../LengthGrowth/LongChords/FitExistence.lean)。逐点取最小值和最大值不增加总变差之和。比较平移后的数据得到与试探集合的斜率上限无关的 Lipschitz 估计。`Variation.fit_periodic` 给出对所有周期 Lipschitz 竞争函数的最小解。
3. [平台函数](../../LengthGrowth/LongChords/VariationPlateau.lean)。在参数圆上取一个带平台的截断函数，它的总变差恰好是高低差的两倍。用它截低极小函数，在目标值更低的邻域中不会增加总变差。
4. `Variation.Fit.flat` 证明 $u$ 在 $z\ne0$ 的开集内局部恒定。`Variation.Free.lip` 证明 $z$ 可以沿用 $f$ 的 Lipschitz 常数。`Variation.Free.square` 给出 $(z^2)'=-2zf'$，包括所有接触点。

沿真实流的时间估计和终时长弦结论需要后续步骤。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.FreeDiscrepancyAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 49 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/FreeDiscrepancyAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 117 个声明，其中 90 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
