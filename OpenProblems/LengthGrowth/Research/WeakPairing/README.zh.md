# 正速度时刻的切向量与二阶弦差分

[验收项 L1](../../../Completion.zh.md) · [原稿式 (10)–(13)](../LongChords/MacroscopicPhase.md) · [局部耗散](../SharpDissipation/README.zh.md) · [停钟部分](../StoppedTransport/README.zh.md)

当物理时间导数 $\alpha>0$ 时，用 $W$ 表示恢复的应力，$S=|W|$，$Z=X_y$。下面核对空间正则性及力项配对需要的极限。各项均在一个周期上计算。

1. [`from_active`](../../LengthGrowth/LongChords/ActiveTangents.lean) 由实际曲线子列获得两端一致的应力值。通过周期原函数识别 $Z=mW/S^2$，接缝两侧的导数相同。
2. [`Moving.sq` 和 `Moving.paid`](../../LengthGrowth/LongChords/TangentEnergy.lean) 从反演的距离公式和式 (10) 得到 $Z$ 的绝对连续性、$Z_y$ 的平方可积性以及 $\alpha\int |Z_y|^2$ 的统一界。
3. [`second_sq` 和 `second_limit`](../../LengthGrowth/LongChords/SecondChords.lean) 证明二阶差分
   $$
   \frac{X(y+h)-2X(y)+X(y-h)}{h^2}
   $$
   的平方积分由 $\int |Z_y|^2$ 控制，并在 $Z$ 可导处收敛到 $Z_y$。代码中的伴随差分取相反号。
4. [`weak_limit`](../../LengthGrowth/LongChords/WeakPairing.lean) 给出与任意平方可积力配对的极限。对差值 $f$ 与力 $g$，把 $|fg|$ 分为至多 $\varepsilon f^2$ 的部分及余项。余项由 $g^2/\varepsilon$ 控制，再令 $\varepsilon$ 趋零。无需假定力连续。

下一步将这些估计用于相位梯度的差分，核对式 (13) 中的系数。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.WeakPairingAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 314 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/WeakPairingAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 4250 个声明，其中 3054 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
