# 在真实曲线上核对波段导数和终点匹配

[分类索引](../NearMinimum/README.zh.md) · [匹配刚性](../CutWaveBridge/README.zh.md) · [研究稿第 4 节](../HighStress/NearMinimumClassification.md)

## 在相位反函数上求导

[`Chart.motion`](../../SolitonClassification/NearMinimum/DrivenMotion.lean) 从截面发出的带驱动弧长方程出发，在相位反函数的正则点推出 `Arc.Motion`。这里 $X(t)$ 是内层弧长，$t$ 是立方根相位。应力模平方根记作 $r$，则

$$
 X'(t)=\frac{3t^2}{r}\left(1+\frac{h p}{2r^3}\right)^{-1}.
$$

把这个因子代入应力标架的精确导数，即得幅度、纵向坐标、修正横向量及转角的四个演化式。`Chart.cost` 核对了两种坐标下的横向修正系数。

## 在真实曲线中定位截面

[`Placed.curve` 与 `Placed.tangent`](../../SolitonClassification/NearMinimum/PhysicalLaunch.lean) 证明截面发出的方程解就是曲线在该处的带符号缩放，并把径向转角和波段转角接成实际切线。若截面距离为 $R$，缩放 $\lambda=(1+R)^{-1/3}$，取向 $e=\pm1$，则应力模平方根乘以 $\lambda$，纵向、横向投影同乘 $e\lambda^3$，未经修正的冲量乘以 $e\lambda^4$。

## 在同一个参数位置比较

[`physical_matches`](../../SolitonClassification/NearMinimum/PhaseMeeting.lean) 只需两个慢时间对应相同的有向参数。过周期接缝时，曲线喷射和切向量都由周期性精确相等。代入上述缩放即可得到四条匹配关系。

这里仍须构造相位反函数并证明其终点满足这个有向参数等式。单波段界与固定相位初始极限也需要独立验证。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.PhaseMeetingAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1642 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/PhaseMeetingAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 2488 个声明，其中 1730 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
