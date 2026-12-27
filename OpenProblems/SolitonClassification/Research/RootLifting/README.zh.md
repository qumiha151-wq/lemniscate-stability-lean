# 零旋转极限处的解析弧所需的实根换参数

[原稿第 2 节末](../../Pitch/EnergyCappedPitchSpectrum.txt) · [非圆极限](../PitchAttainment/README.zh.md) · [实根引理](../../SolitonClassification/PitchSet/RootLifting.lean)

这一步用于证明解析弧能延伸到参数为零的端点。即使正半轴上的根连续，也可能在端点出现分数次幂。例如 $\sqrt t$ 在 $t=s^2$、$s>0$ 时等于解析函数 $s$。

设单变量实多项式 $P_t$ 的系数在 $t=0$ 处解析，次数有上限，$P_0$ 并非零多项式。在充分小的 $t>0$ 上取连续实根 $f(t)$。`root_limit` 表明有界的这种根有唯一极限。若极限为 $b$，`root_lift` 给出正整数 $d$ 和在 0 处解析的 $g$，使 $g(0)=b$，且在充分小的 $s>0$ 上 $g(s)=f(s^d)$。

1. [局部整式与次数](../../SolitonClassification/PitchSet/EndpointDegree.lean)用仓库已有的实解析预备定理，在极限根附近得到首一方程。平移未知数去掉次高次项。
2. [幂次替换](../../SolitonClassification/PitchSet/EndpointPower.lean)按各系数的消失阶选出缩放，使新方程在极限时至少有一个低次系数非零，同时保持次高次系数为零。
3. [实根的端点延拓](../../SolitonClassification/PitchSet/RootLifting.lean)由中间值定理和极限多项式实根有限性确定新根的极限。若该点的重数等于原次数，中心化便强迫极限多项式是单项式，与上一步矛盾。于是用严格较小的次数归纳。

[解析弧定理](../ZeroPitchArc/README.zh.md)把实根换参数接回射击数据与实际闭合解。

## 复核

在 [SolitonClassification](../../lakefile.lean) 运行 `lake build SolitonClassification.PitchSet.RootLiftingAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 397 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/PitchSet/RootLiftingAudit.lean)覆盖本次导入的 `ClosedSimilarity.Preparation.PitchSet` 中 35 个声明，其中 31 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
