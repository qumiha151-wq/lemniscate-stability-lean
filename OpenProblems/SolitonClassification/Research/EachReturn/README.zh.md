# 从长段返回到原曲线交点

在实际轮廓上取相隔整数波的两处起点。第一支再前移半波，第二支沿反向参数比较。设长段返回 $N$ 次恰多走 $r$ 个波，$\rho=r/N\in(0,1)$。角度归一化必须和物理坐标相容。若 $\rho=1/2$，还要求两次返回恰多走一个波。

[`Series.Return.crosses`](../../SolitonClassification/Sheets/LocalExhaustion.lean) 证明，每个这样的返回在对应候选点附近恰有一个横截交点。这里的相等是原曲线位置相等，横截是原曲线两条切线的行列式非零。第一支所在的波可以随序列改变，要求从初始截面到这一波的慢时间收敛，波数趋于无穷。

## 关键对应

1. 用[半波位置增量](../../SolitonClassification/Sheets/ArcReadout.lean)校准[慢状态的线性化](../../SolitonClassification/Sheets/FrameReadout.lean)。[`return_pair`](../../SolitonClassification/Sheets/ReturnPair.lean) 给出起点横坐标差的极限 $\sqrt{2/w}\,(\rho-1/2)P\gamma$。因此普通返回满足[弧段极限](../ArcConvergence/README.zh.md)中的位移条件。
2. [`Return.intersection`](../../SolitonClassification/Sheets/GeometricReturn.lean) 对 $\rho=1/2$ 使用[二阶分离](../OppositeCrossing/README.zh.md)。[`Isolated.physical`](../../SolitonClassification/Sheets/LocalIntersection.lean) 将两种情形统一换回原曲线。
3. [`Return.limits`](../../SolitonClassification/Sheets/LocalExhaustion.lean) 证明任意收敛的参数偏移都只能落在同一候选点。[`Located.one_sheet`](../../SolitonClassification/Sheets/BoundedOffsets.lean) 排除同一支上有界偏移产生的额外交点。

这里还没有排除偏移无界的序列。要得到全局计数，必须先证明所有相交参数都落入相应局部区间。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Sheets.EachReturnAudit`。本组 13 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1571 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Sheets/EachReturnAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Sheets` 中 855 个声明，其中 593 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
