# 从任意应力峰值向两侧比较

[余项索引](../Remainders/README.zh.md) · [一阶修正](../../SolitonClassification/Remainders/ObliqueTrial.lean) · [三种幂的积分](../../SolitonClassification/Remainders/PeakSymmetrization.lean)

取最大应力处为原点，在初始应力方向的标架内令 $Z=X(0)/(DA)$，$v=\operatorname{Im}Z$，$\delta=A^{-2/3}$。使用[峰值时钟](../PeakResiduals/README.zh.md)，左右分别由 $Z$ 与 $-Z$ 出发。设 $C$ 满足 `Excess.Stage` 的尺度条件，$Q=\arccos(30C\delta)$。

`middle` 证明，对 $j=1,2,3$，

$$
 2\int_0^Q(\cos^2 x+v^2\sin^2 x)^{j/2}\,dx
 \le \int_0^Q(r_+^j+r_-^j)\,dx +3288C^5\delta^2 .
$$

这里 $r_\pm$ 是应力模的平方根除以 $A$。没有假设 $v=O(\delta)$。一般峰值下，旋转率 $b$ 在位置比较中多出实修正 $bv\,x\sin x/2$，速度中多出其导数。两侧的速度取一侧的复共轭再相加，这项与原有的一阶虚修正都消掉。位置的实部之和也只剩二阶误差。

`pair_moment` 用幂函数的凸性把速度误差传给三种幂。看似奇异的 $\delta^3/\cos^2 x$ 积分至 $Q$ 仍是二阶量。这里的积分止于 $Q$，余下的小弧与整周期的比较另行处理。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Remainders.PeakSymmetrizationAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1584 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Remainders/PeakSymmetrizationAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Remainders` 中 40 个声明，其中 32 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
