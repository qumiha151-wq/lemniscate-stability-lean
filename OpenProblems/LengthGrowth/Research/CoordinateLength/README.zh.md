# 弯曲坐标的时间连续性与长度换元

[原稿](../LongChords/LengthRecovery.md) · [相位导数的连续性](../PhaseContinuity/README.zh.md) · [长度恢复](../LengthFromStress/README.zh.md) · [Lean 证明](../../LengthGrowth/LongChords/CoordinateLength.lean)

在内部闭时间区间上，设 $a=A(y,t)$ 是弯曲坐标到相位坐标的提升，$X(y,t)=\widehat X(A(y,t),t)$。原稿在正则时刻给出
$$
 A_y=M r(A,t),\qquad X_y=M(r\widehat X_a)(A,t),\qquad r=|\widehat X_a|.
$$
这里把从这些关系到每个时刻的长度结论分成三步。

1. [`Pullback.Chart.compose`](../../LengthGrowth/LongChords/PhaseComposition.lean) 使用 $A(y+1,t)=A(y,t)+\mathcal P$ 以及 $A_y\ge c>0$，将空间 $L^2$ 误差平方放大至多 $1/c$ 倍。先固定邻近的正则时刻，利用其连续周期函数处理移动复合，再用这一误差界延拓。例外时刻只需要提升联合连续。
2. [`Strong.rad`、`Strong.mul` 和 `recognized`](../../LengthGrowth/LongChords/BendingGradient.lean) 给出速度、乘积的时间连续代表。对每个 $x\in[0,1]$ 用区间积分测试，再由原函数确定导数，证明代表确实等于每个时刻的 $X_y$。
3. `components` 从相位方程的导数迹得到两个弯曲坐标分量的迹。`profiles` 建立空间平方范数连续性、正则时刻的比较函数和全区间等式
$$
 \frac1b\int_0^1 |X_y|\,dy
 =\frac1b\int_0^{\mathcal P} |\widehat X_a|\,da .
$$
`physical_length` 与有限频率估计合用，得到 $L_j/K_j$ 在内部紧时间集上一致收敛到右端。

## 使用范围

`Change` 要求正则时刻两坐标的微分关系、相位梯度的连续周期性和上界，以及提升的连续性与正下界。`Motion`、`Regular`、`Annulus` 和两个 `Admissible` 是相位方程与时间估计的输入。还使用极限位置的时间连续性与位置收敛 `Uniform`。长度结论另用两分量的 `Sequence.Limit` 及振荡器 `Wave`。从光滑流构造这些数据属于上游步骤。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.CoordinateLengthAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 191 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/CoordinateLengthAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 966 个声明，其中 656 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
