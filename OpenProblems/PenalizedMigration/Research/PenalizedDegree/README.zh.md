# 整段系数共用同一转数和初值

[`Signed.all_iff`](../../PenalizedMigration/Carrier/UniformWinding.lean)把下面的加强命题归结为构造相对间隔任意大的嵌入自由流例子。两者在 Lean 中已证明等价。

给定任意非零整数 $n$、有限 $\Gamma\ge0$ 和 $B>0$，存在 $L_0,\tau,\sigma>0$，使每个 $0<L\le L_0$ 都有初始总长度为 $L$ 的同一条正则光滑闭曲线 $U$，满足

- 对每个 $\gamma\in[0,\Gamma]$ 都有光滑纯法向惩罚流，初始参数化为 $U$，在 $[0,\tau L^4]$ 上转数恒为 $n$。
- 初始曲线处处在水平轴上方，观察时刻所有曲线都严格在 $y=-(B+\sigma)L$ 下方。
- 当且仅当 $|n|=1$ 时初始参数化无自交。各个 $L$ 的 $E(U)L$ 可以取相同的值。

## 如何选择曲线

[`Signed.of_free`](../../PenalizedMigration/Carrier/SignedShortLengths.lean)对单个目标 $B,n$ 也可用，只需一个目标倍数为 $B|n|$ 的自由流严格例子。[自由流与整段系数的等价性](../FreeToPenalty/README.zh.md)给出共同的嵌入初始曲线，再[统一选取方向和遍历次数](../../PenalizedMigration/Carrier/JointOrientation.lean)。曲率和弹性力随方向同时变号，所以[法向速度方程](../../PenalizedMigration/Carrier/SignedEquation.lean)保持不变。

[`Signed.budget`](../../PenalizedMigration/Carrier/SignedBudget.lean)给出了更具体的参数依赖。系数上界可以取 $D/L^2$，所得弯曲能乘长度恰好是重启时该乘积的 $n^2$ 倍。[`Signed.of_slices`](../../PenalizedMigration/Carrier/UniformWinding.lean)将结论接到自由流侧的逼近假设上。

固定正惩罚系数时，已证明的长度范围为每个充分小的正长度。任意指定长度的情形仍待研究。

## 接续证明

[同一条运动的所有有向遍历](../CommonSwitch/README.zh.md)固定系数时先选运动，再同时得到全部非零转数，保持绝对间隔。

## 复核

在 [PenalizedMigration](../../) 运行 `lake build PenalizedMigration.Carrier.PenalizedDegreeAudit`。本组 6 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 763 个模块，已有依赖按源码和编译对象的哈希核对后复用。[公理检查](../../PenalizedMigration/Carrier/PenalizedDegreeAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Signed` 中 29 个声明，其中 22 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
