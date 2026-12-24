# 带长度惩罚的闭曲线整体迁移

**[主定理已通过 Lean 核验](../EmbeddedPenalty/README.zh.md)** · [正惩罚证明](../../PenalizedMigration/Carrier/EmbeddedPenalty.lean) · [自由流构造](../../../Migration/Research/EmbeddedMigration/README.zh.md)

本页对应[英文稿](../../../Migration/Research/Simple/Simple.tex)第 13 节，讨论 Huisken 的长度惩罚问题。

设 $F=k_{ss}+k^3/2$，法向速度为 $-F+\gamma k$。对给定 $B>0$ 和 $\Gamma\ge 0$，可以选同一条初始简单闭曲线、同一时刻和同一分隔线，使 $0\le\gamma\le\Gamma$ 的所有流都越线，且投影间隔大于初始长度的 $B$ 倍。

**已证等价性。** 对每个固定的 $B,\Gamma\ge0$，上面的存在命题与一个初始嵌入的严格自由流例子等价，见[推导](../FreeToPenalty/README.zh.md)和 [Lean 定理](../../PenalizedMigration/Carrier/FreeEquivalence.lean)。

先取自由流的严格例子。在固定的光滑时间区间上，小系数连续依赖给出共同的正余量。把长度乘以 $a>0$、时间乘以 $a^4$ 后，曲率乘以 $a^{-1}$，$F$ 和法向速度乘以 $a^{-3}$。所以先解系数为 $a^2\gamma$ 的方程，再作这个缩放，就得到系数为 $\gamma$ 的方程。选取 $a$ 使 $a^2\Gamma$ 小于连续依赖允许的阈值。投影间隔和初始长度都乘以 $a$，比值不变。[统一缩放与可选初始长度](../UniformPenaltyScaling/README.zh.md)给出更具体的范围。存在 $D>0$，只要 $L>0$ 且 $\Gamma L^2\le D$，就可以把初始长度指定为 $L$。

[终止弧长积分判据](../WeakTerminal/README.zh.md)证明了更弱的比较条件也足够。小系数下如果终止曲线的弧长测度弱收敛，就能推出最低投影收敛。这一步允许终止曲线自交。

[初始能量与间隔](../PenaltyEnergy/README.zh.md)可以同时控制。每一条解的初始长度 $L$ 都计入全部遍历，能量长度积 $E(0)L$ 可超过任意给定下限。允许的正长度范围取决于该下限、间隔比与惩罚区间。

## 任意转数的扰动证明

| 已核验的步骤 | 范围 |
| --- | --- |
| [固定转数的频谱扰动](../WindingFlow/README.zh.md) | 给定自由频谱解，固定角度增量和初始形状，改变标量初值。 |
| [角度方程和常系数](../WindingRates/README.zh.md) | 从频谱解推出时间导数，完整保留转数对曲率的贡献。 |
| [从等速自由流到频谱解](../FreeReference/README.zh.md) | 假定一条等速参数的光滑自由流，平均切向速度为零。 |
| [平面曲线闭合与纯法向速度](../PlaneClosure/README.zh.md) | 各系数共享初始参数化，终止时刻可不同。 |
| [共同物理时间与双向距离](../CommonClock/README.zh.md) | 比较任意严格缩短的时间区间，假定零系数重建与基准路径相符。 |
| [等速自由流的稳定性](../GaugeStability/README.zh.md) | 已去掉零系数重建假设，覆盖任意内部闭区间。 |
| [恢复原参数并得到等价性](../FreeToPenalty/README.zh.md) | 给定一个严格自由流例子，得到整个有界系数区间的共同初值、时间和分隔线。 |
| [整段系数的转数和长度](../PenalizedDegree/README.zh.md) | 对每个非零转数，允许指定充分小的初始总长度。 |
| [同一条运动的所有有向遍历](../CommonSwitch/README.zh.md) | 一次切换条件下，所有非零转数共用时间、分隔线和绝对间隔。 |

**验证范围。** [任意目标间隔的自由流例子](../../../Migration/Research/EmbeddedMigration/README.zh.md)已接入上述推导。固定一个正系数时，结论允许指定充分小的正长度。转数为零的具体构造有[独立复核入口](../../KernelReplay/README.zh.md)。
