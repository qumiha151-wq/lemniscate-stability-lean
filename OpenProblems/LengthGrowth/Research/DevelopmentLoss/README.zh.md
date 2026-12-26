# 单尺度弦长判据和展开角损失

[目录](../LongChords/README.zh.md) · [原稿](../LongChords/ChordLoss.md) · [弦长定理](../../LengthGrowth/LongChords/ChordCriterion.lean) · [展开角](../../LengthGrowth/LongChords/DevelopmentLoss.lean)

固定一条正向法向自由弹性流。在 $t\ge1$ 取 $r=t^{1/4}$，弧长参数按周期延拓。
`Trajectory.chord_criterion` 证明
$$
L(t)=O(t^{1/4})\quad\Longleftrightarrow\quad
\sup_{t\ge1}\frac1{r^2}\int_0^L(r-|X(s+r)-X(s)|)\,ds<\infty .
$$
常数允许依赖这条流。这个条件并非对每条流都成立。[任意整数转数的反例](../AllTurnLimits/README.zh.md)有额外的对数因子。

## 共同估计

* [WindowBudget](../../LengthGrowth/LongChords/WindowBudget.lean) 在 $rE\ge 1$ 和 $r^4D\le E$ 下给出 $W\ge1$，满足 $(rk)^2\le W$ 及 $W^3\le 2^{24}(rE)^2$。在任意整周期上，$W(rk)^2+(r^2k_s)^2$ 的积分至多为 $5Wr^2E$。
* [ChordIntegral](../../LengthGrowth/LongChords/ChordIntegral.lean) 在每段弧上用 $u(1-u)$ 加权，投影到该段位移除以 $r$ 的向量。零弦也适用。整圈积分后，若弦长损失至多 $B$，则 $rE\le400BW$。
* `Trajectory.from_windows` 把此类估计用于 $tE^4$ 的上障碍。越过障碍需要的导数符号与能量耗散律矛盾。最后用已有的能量与长度增长等价定理。

## 任意接缝

若 $\delta_s=k-\sin(\delta)/r$，从 $a$ 起算的损失是 $B=r^{-1}\int_a^{a+L}(1-\cos\delta)\,ds$。
`Test.Window.by_angle` 用 $rk\sin\delta$ 的导数得到 $rE\le (20B+2)W$，端点分别估计。`Trajectory.from_development` 只要求每个时刻有一个一致有界的选择。反向的 `Trajectory.all_angles` 对所有起点和所有解给出一致上界。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.DevelopmentLossAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 167 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/DevelopmentLossAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 122 个声明，其中 94 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
