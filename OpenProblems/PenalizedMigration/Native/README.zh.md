# 正长度惩罚下的闭曲线迁移

**另有一份只用标准公理的完整证明。** 见[新的 Lean 入口与复算说明](../KernelReplay/README.zh.md)。下文记录原先采用原生判定的版本。

**一个邻域内全部形状共用缩放阈值。** 对任意有界惩罚范围，邻域内所有曲线的充分小正比例缩放都能整体迁移。邻域可以在选定惩罚范围之前固定。[正惩罚邻域定理](PenalizedOpenVerified.lean) · [证明及复算](../Research/OpenMigration/README.zh.md)

[最终定理](PenalizedVerified.lean) · [解析传递证明](../Research/ParameterTransfer.zh.md) · [解的精确定义](../PenalizedMigration/ChargeProof.lean) · [公理审计](../Research/ParameterVerification.json)

给定任意 $\lambda>0$，有一条闭浸入在 $E_\lambda=\tfrac12\int k^2\,ds+\lambda L$ 的纯法向流下，从完全位于上半平面变为完全位于下半平面。初始曲线的形状与 $\lambda$ 无关。若 $c>0$ 是初始缩放，存在同一个 $\epsilon>0$，使 $|\lambda|(8c)^2<\epsilon$ 的所有选择都可行。

[复算说明](../../Migration/Native/README.zh.md) 给出了两个独立项目的编译命令。这里只从自由流输入一次 454 段证书，最终定理继承 908 个原生求值依赖。参数扰动、恢复物理时间、消去切向速度和保持越线全用解析证明完成。窗口宽度是存在性结论。旧版定量证明中的指定缩放不在这个定理的断言中。

[完整复核记录](../../Migration/Native/PlainReplay.json)包含全部 454 段及两个邻域定理的再验证结果。两个迁移问题各有独立的最终定理，共用同一个自由流轨道。
