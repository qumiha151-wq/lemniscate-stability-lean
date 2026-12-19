# 应力消失时的径向运动

[总定理](../../SolitonClassification/Limits/RadialLimit.lean) · [直线公式](../../SolitonClassification/Limits/RadialSegment.lean) · [连接时间](../../SolitonClassification/Limits/RadialBridge.lean) · [多段拼接](../Chain/README.zh.md) · [核验记录](verification.json)

沿用[高应力极限](../Limits/README.zh.md)的缩放和记号，$Y$ 表示极限位置，$W$ 表示极限应力。设 $I$ 是开区间，且在 $I$ 上恒有 $W=0$ 和 $Y\ne0$。存在单位向量 $v$ 和不属于 $I$ 的实数 $b$，使得

$$
Y(t)=(t-b)v,\qquad W(t)=0,\qquad t\in\overline I .
$$

因此运动沿着一条射线，速率为 1。对 $I=(s,t)$，有

$$
t-s=\big|\,|Y(t)|-|Y(s)|\,\big| .
$$

如果两个端点的半径相等，就不能在两点之间插入正长度的这种连接段。公式允许端点到达原点。

还有一条更强的局部结论。在位置与应力已收敛的同一列曲线上，**原曲线的单位切线也在 $I$ 的每个紧子区间上一致收敛到 $v$**。这条结论没有延伸到应力非零的穿越区间，也没有规定 $Y=W=0$ 处如何拼接。

## 如何排除折返

1. [局部应力估计](../LocalStress/README.zh.md)说明，若有固定大小的缩放法向力，则任意给定的短窗口内都会[检测到正的应力](../../SolitonClassification/Limits/StressDetection.lean)。在 $W=0$ 的开区间内部，这与应力一致收敛矛盾，故法向力[局部一致趋于零](../../SolitonClassification/Limits/NoForce.lean)。
2. 把平面视作复数。法向投影恒等式给出 $T_n^2\to(Y/|Y|)^2$。固定一个观察点，若切线 $T_n$ 在该点沿子列趋于 $v$，则附近切线只能落在 $v$ 和 $-v$ 的两个小圆盘内。圆盘互不相交，连续性保证[只能选择其中一个](../../SolitonClassification/Limits/DirectionChoice.lean)。
3. 对位置取导数，所有子列给出的方向都必须是同一个 $Y'$。因此得到[允许观察点移动的整列收敛](../../SolitonClassification/Limits/RadialTangent.lean)。由于 $Y'$ 平行于 $Y$，单位向量 $Y/|Y|$ 的导数为零。再由 $Y'$ 的连续性和单位长度得出[方向固定](../../SolitonClassification/Limits/ConstantTangent.lean)。

## 复核

在 [SolitonClassification](../../) 下执行 `lake build SolitonClassification.Limits.RadialAudit`。本轮 11 个模块通过 Lean 4.33.1 编译且无警告，依赖图共 258 个模块，已核验的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/RadialAudit.lean)覆盖所导入的 `ClosedSimilarity.Limits` 中 599 个声明，其中 459 个定理。只允许 `propext`、`Classical.choice` 和 `Quot.sound`。
