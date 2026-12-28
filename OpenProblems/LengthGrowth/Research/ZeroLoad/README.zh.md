# 回返积分与零点

[原稿第 5 节，式（16）至（18）](../LongChords/PhaseThroughZeros.md) · [活动切片](../../LengthGrowth/LongChords/ZeroFiber.lean) · [原函数](../../LengthGrowth/LongChords/ZeroLever.lean) · [积分估计](../../LengthGrowth/LongChords/ZeroLoad.lean)

令 $S=|W|$，$A$ 是区间上 $\sqrt S$ 的上界。对第 $i$ 个坐标使用有界原函数

$$
S W_i\arctan\frac{X_i-u}{mr}.
$$

`Cap.extend_ac` 和 `Cap.Fiber.lever_ac` 说明即使位置有跳跃，该乘积仍绝对连续。应力为零时乘积消失，积分时无需逐个枚举正应力分支。

`Cap.Fiber.loaded` 在长度至多 $8r$ 的区间 $I$ 上给出

$$
\int_I A\,\frac{W_i^2}{S}\frac{dy}{1+((X_i-u)/(mr))^2}
\le 36 r A^5+2r^2 \int_I \sqrt S\,|W_y|^2\,dy.
$$

左端在 $S=0$ 处取零。这样的分母可以直接控制短弦上的梯度，省去按距离分层求和。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroLoadAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 428 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroLoadAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 1705 个声明，其中 1309 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
