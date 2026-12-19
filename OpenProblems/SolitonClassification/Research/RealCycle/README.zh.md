# 有理转角、最短闭合周期与无自交解

[全部小有理转角](../../SolitonClassification/Limits/SmallRational.lean) · [固定转数](../../SolitonClassification/Limits/ManyRoots.lean) · [无自交解](../../SolitonClassification/Limits/EmbeddedBranches.lean) · [核验记录](verification.json)

**任意充分大的偶数都能成为一条无自交闭合纯伸缩解的简单拐点数。** 两个方向都可以实现。这里的无自交针对一个最短闭合周期的半开区间，不重复计入终点。

[同一转角下的唯一性及逆向分类](../AngleClass/README.zh.md)说明这些例子覆盖高应力双拐点情形，重复遍历由覆盖次数记录。

## 精确结论

设 $R$ 是任意给定的应力下限。若非零转角 $\alpha=2\pi m/j$ 的绝对值充分小，$m\in\mathbb Z$，$j>0$，分数已约分，则存在[实际闭合曲线](../../SolitonClassification/Limits/RealCycle.lean)，具有以下性质。

| 量 | 取值或结论 |
| --- | --- |
| 相似方程 | $k''+k^3/2=-X\cdot N$，纯伸缩 |
| 最大应力 | 严格大于 $R$ |
| 最短支撑周期 | 转角 $\alpha$，恰有两个简单变号拐点 |
| 最短闭合周期 | 恰好 $j$ 个最短支撑周期 |
| 总转角与拐点数 | $2\pi m$ 和 $2j$，可从任意一点开始计数 |

固定任意非零整数 $m$ 和 $\delta<1$ 后，对所有充分大且与 $m$ 互素的 $j$，还可使最小应力与最大应力之比大于 $\delta$。当 $m=\pm1$ 时，[一圈嵌入判据](../../SolitonClassification/Limits/SmallTurning.lean)确保所构造的曲线没有自交。

## 怎样从相位回到曲线

取[解析分支](../CycleGraph/README.zh.md)上的解，以 $A^2=\sqrt2/\varepsilon$ 表示**截面**应力。令 $E=e^{i\psi}$，其中 $\psi'=\varepsilon B$。用复数表示平面向量，定义

$$
\frac{ds}{dt}=A\varepsilon D,\quad
X=A(x+iy)E,\qquad T=(M^2-iV)E,\qquad
k=\frac{\sqrt2 A M}{u}.
$$

相位振子取正峰为起点。[弧长时钟](../../SolitonClassification/Limits/ArcClock.lean)在实轴上可逆。直接求导得到[弧长形式的 Frenet 方程](../../SolitonClassification/Limits/ArclengthFrenet.lean)和[法向投影等式](../../SolitonClassification/Limits/NormalProjection.lean)。应力模为 $A^2/u^2$，所以实际最大值至少为 $A^2$。由此得到[满足原相似方程的闭曲线](../../SolitonClassification/Limits/ConstructClosed.lean)。

每过一个振子周期，位置与单位切向一起旋转 $\alpha$。切向相对 $E$ 的角有一个周期性的实值提升，因此[转角等式](../../SolitonClassification/Limits/BranchTurning.lean)保留整数圈数。沿整条曲线，曲率和曲率导数能辨认振子穿过零点的方向。于是[曲率的任何正周期](../../SolitonClassification/Limits/PrimitiveBranch.lean)都是支撑周期的整数倍。再利用互素条件，就得到[第一次闭合](../../SolitonClassification/Limits/LeastClosure.lean)恰在第 $j$ 圈。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.RealCycleAudit`。本组 28 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 520 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/RealCycleAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 2301 个声明，其中 1783 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
