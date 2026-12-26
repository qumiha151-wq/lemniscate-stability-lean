# 有向平均曲率给出的力估计

[共同圆盘](../../README.zh.md) · [Lean 证明](../../TurnCenterFlow/CurvatureForceTest.lean)

在一条弧长参数曲线上，设 $L$ 为长度，$n$ 为非零带符号转数，$\mu=2\pi n/L$。用 $\langle\cdot\rangle$ 表示弧长平均。定义
$$
 u=k/\mu-1,\quad t^2=\langle u^2\rangle,\quad
 Q=\langle (k_s/\mu^2)^2\rangle,\quad
 f=(k_{ss}+k^3/2)/\mu^3 .
$$

`Slice.excess` 给出 $2EL-(2\pi n)^2=4\pi^2 n^2t^2$。用 `Slice.force_pair` 消去三次矩，

$$
 \langle(3-u)f\rangle=\tfrac32+3t^2+Q-\tfrac12\langle u^4\rangle .
$$

`Slice.moment` 使用[周期四次矩界](../../../../LengthGrowth/LengthGrowth/ActualFlow/NashDeficitTurn.lean)。写 $\langle u^4\rangle=zt^4$，可以取 $z\ge0$ 使
$(3z^2+4\pi z+3)t^2\le4\pi^2 n^2Q$，包括 $t=0$。因此得到两种原稿需要的下界。

- 当 $|n|t^2\le5/4$ 时，`Slice.many_force` 给出 $\tfrac32(1+t^2)$。
- 当 $|n|=1$、$t\le0.56$ 且 $\sqrt Q\ge1.98t$ 时，`Slice.one_force` 给出 $\tfrac32+6t^2$。这里用 $3z^2+4\pi z+3\ge45z-88$ 直接估计，省去了原稿中对曲率偏差最大值的估计。

## 复核

在 [TurnCenter](../../lakefile.lean) 运行 `lake build TurnCenterFlow.CurvatureForceTestAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 186 个模块，未变动的依赖按哈希复用。[公理检查](../../TurnCenterFlow/CurvatureForceTestAudit.lean)覆盖本次导入的 `MigrationGeometry.Flow.TurnCenter.Actual` 中 121 个声明，其中 97 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
