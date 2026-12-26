# 径向部分的四个差分量

[分类索引](../NearMinimum/README.zh.md) · [转角积分](../RadialAngle/README.zh.md) · [截面刚性](../TerminalRigidity/README.zh.md)

比较两组真实的双侧径向弧。每侧均取同一符号、同一高度的截面。以共同的正数 $d$ 归一化所有差分，记两个截面半径比、公共旋转参数的差商极限为 $U,V,K$，两个实际转角的差商极限为 $L_+,L_-$。

**主结论**　[`Normalized.response`](../../SolitonClassification/NearMinimum/RadialResponse.lean) 表明，在 `Normalized` 假设下可以同时提取两个转角差商的极限，且
$$
                  (U,V,K,L_+-L_-)\ne(0,0,0,0).
$$
归一化要求两端径向三分量的加权差分界为 1，并且两侧的加权差分、半径比差分、旋转差分不能同时压到 $1/2$。

## 证明要点

1. [AngularSecants](../../SolitonClassification/NearMinimum/AngularSecants.lean) 在归一化差分中保留积分尺度的变化。以 $t\ge0$ 表示从截面倒走的时间，截面一侧的极限密度恰好是 $\kappa tP_k(-t)$ 的导数。该原函数在零点及无穷远都为零。因此整段转角差商的极限只取决于中心窗口。
2. [RadialResidual](../../SolitonClassification/NearMinimum/RadialResidual.lean) 估计时钟、旋转项和三次项。参数差商极限为零时，只需在一个固定的初始窗口取得改进界，即可把它传到整条径向弧。
3. [RadialResponse](../../SolitonClassification/NearMinimum/RadialResponse.lean) 将第四分量的内段衰减同截面极限接起来，排除未被端点捕捉的加权最大值。若四个量全零，角度能量法使两侧中心变分同时消失，因而两侧的加权界都可改进到 $1/2$，与归一化矛盾。

该结果给出径向部分的必要条件。完整唯一性还需要把不同候选解归一化，并从振荡弧的闭合条件推出四个差分量同时为零。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.RadialResponseAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1624 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/RadialResponseAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 1476 个声明，其中 1041 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
