# 从回程投影损失恢复切向

[`Local.Test.tangent`](../../SolitonClassification/Excess/TangentRecovery.lean) · [回程积分](../../SolitonClassification/Excess/ReturnIntegral.lean) · [证明索引](../LengthExcess/README.zh.md)

设 $E$ 是单位向量。弧长参数下的投影损失满足精确等式

$$
 (b-a)-\langle X(b)-X(a),E\rangle
 =\frac12\int_a^b|T-E|^2\,ds .
$$

对 $L-\Lambda_* A\to0$ 的序列，取 $E$ 为最大应力点的反向单位应力，比较弧以外的整段回程上右端趋于零。`Vanishing.tangent_integral` 证明了这个固定方向版本。要控制真实转角，还须排除切向在短区间内快速偏转。

## 一个适用于任意移动观察点的尺度

[`ObservationScale`](../../SolitonClassification/Excess/ObservationScale.lean) 在点 $s$ 取

$$
 R=\max\{1, |X(s)|,\sqrt{|S(s)|}\}.
$$

若生成元趋于 $1$，且在 $[s-\delta R,s+\delta R]$ 上相对于 $E_i\to E$ 的投影损失趋于零，其中 $\delta>0$ 固定，则 $T(s)\to E$。这个结论也适用于观察点趋近相似中心的情形。

1. 投影恒等式控制每条子弦。重标度后位置增量逐点趋于 $tE$。
2. [`WindowDetection`](../../SolitonClassification/Excess/WindowDetection.lean) 用短弦的一阶余项证明，若切向仍与 $E$ 相隔固定距离，则 $R^2\to\infty$。
3. 在这个极限中，非零应力会将极限速度降到 $\gamma<1$，与直线的单位速度矛盾。故应力在开区间内恒为零。由尺度定义，极限位置在原点时刻的模为 $1$。
4. 法向力若仍有尖峰，就会在固定邻域内产生非零应力。排除后，投影方程确定切向的平方。连续性确定有向分支，微分极限确定其值恰为 $E$。

这里的投影损失取物理弧长单位。仅有归一化长度趋于最小值不足以直接套用这一结论。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Excess.TangentRecoveryAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1574 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Excess/TangentRecoveryAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Excess` 中 1366 个声明，其中 1030 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
