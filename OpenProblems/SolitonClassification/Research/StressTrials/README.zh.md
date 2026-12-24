# 用正弦、余弦直接比较慢运动

[`accuracy`](../../SolitonClassification/Excess/OscillatorComparison.lean) · [`peak_free` 与 `linearTrial`](../../SolitonClassification/Excess/StressTrials.lean) · [证明索引](../LengthExcess/README.zh.md)

沿用[换元和记号](../PeakResiduals/README.zh.md)。试探曲线满足 $m(0)=U(0)$、$n(0)=1$、$m'=n$。若在同一区间内

$$
 \|(d-1)U+n'+m\|\le a,
$$

则存在统一常数 $M$ 使

$$
 \|V(x)-n(x)\|\le 2ax+\frac{M\varepsilon}{\cos^2 x},\qquad
 \|U(x)-m(x)\|\le 8a+\frac{M\varepsilon}{\cos x}.
$$

证明只需一次投影。令 $F=U_1-m$、$G=V_1-n$，固定终点 $x$，对
$\sin(t-x)F(t)+\cos(t-x)G(t)$ 求导，未扰动的项恰好抵消。用 $\sin t/\cos^2t$ 控制余项的累积，再用 $\tan t$ 积分一次得到位置估计。动量估计保留了短区间的因子 $x$。

令 $Z=U(0)$，先取 $m_0=Z\cos x+\sin x$，$n_0=\cos x-Z\sin x$。为保留旋转系数 $b$ 的一阶贡献，再取

$$
 m_1=m_0+\frac{ib}{2}(x\cos x-\sin x),\qquad
 n_1=n_0-\frac{ib}{2}x\sin x .
$$

第二组的残差至多为 $b^2\|U\|+|b|\cdot\|U-\sin x\|$。这两个估计对单位生成元和膨胀系数为 1 的情形都适用，无须选择复平方根的分支。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Excess.StressTrialsAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1540 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Excess/StressTrialsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Excess` 中 888 个声明，其中 636 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
