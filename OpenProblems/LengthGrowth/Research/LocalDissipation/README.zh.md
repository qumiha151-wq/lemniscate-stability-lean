# 局部耗散的对偶下界

[原稿第 5 节](../LongChords/MacroscopicPhase.md) · [三个法向矩](../NormalMoments/README.zh.md) · [局部不等式](../../LengthGrowth/LongChords/LocalDissipation.lean)

设 $q$ 是非负的空间权重，$v=(f,g)$ 是测试向量，均为 $C^1$。这里的 $q$ 只表示测试权重。对连续的应力分量 $W_i$ 定义
$$
L(W_i,h)=[hW_i]_0^1-\int_0^1 h' W_i .
$$
即使不知道 $W_i$ 是否有平方可积的导数，这个表达式仍有定义。

* [`NormalCovariance`](../../LengthGrowth/LongChords/NormalCovariance.lean) 在应力标架上写 $v_\parallel=v\cdot\xi$，$v_\perp=v\cdot i\xi$。法向平方的长度加权极限是 $g_*(2v_\parallel^2+v_\perp^2)/3$。
* [`ForceDuality`](../../LengthGrowth/LongChords/ForceDuality.lean) 对实际的力减去法向测试分量配方，利用 $W_y=g f_{\rm force}N$ 分部积分。所得下界的切片极限为
$$
D(q,v)=2L(W_1,qf)+2L(W_2,qg)-
\int_0^1 q\,\frac{g_*}3(2v_\parallel^2+v_\perp^2).
$$
* [`MovingDualTests`](../../LengthGrowth/LongChords/MovingDualTests.lean) 在共同子列的每条耗散有界的移动切片序列上实现这个极限。
* [`ClockPassage`](../../LengthGrowth/LongChords/ClockPassage.lean) 使用时钟速度和有界截断，得到任意可测时间集合上的收敛。
* [`LocalDissipation`](../../LengthGrowth/LongChords/LocalDissipation.lean) 中，`Profile.dual_lower` 给出 $\alpha D(q,v)\le d_q$ 几乎处处成立。这里 `LocalLimit` 要求 $d_q$ 是以 $q$ 测试的损失在各可测时间集上的积分极限。`Profile.total_limit` 对 $q=1$ 验证这个条件，并识别 $d_1=\Delta-\alpha$。

本批保留对偶形式，各固定测试的零测例外集可以不同。取共同极限和在测试向量中优化是后续步骤。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.LocalDissipationAudit`。本组 6 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 273 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/LocalDissipationAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 3208 个声明，其中 2259 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
