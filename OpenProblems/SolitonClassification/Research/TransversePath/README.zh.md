# 从横向偏移恢复位置

设 $D$ 为直径构造的长度尺度，$\delta=D^{-2/3}$。仍记 $P=W/\sqrt{2|W|}$，$J=\operatorname{Im}(\bar P Y)$，$Q=Y^2+6\gamma P^2$。第二反射点的慢时间为 $\tau$，并令 $a$ 表示 $J(\tau)/\delta$ 的极限。

## 几何恒等式

[`Trip.read_height`](../../SolitonClassification/Transverse/ReadHeight.lean) 给出

$$(Y_1^2+6\gamma P_1^2)Y_2=Y_1\,\operatorname{Im} Q/2+6\gamma P_1J.$$

反射使 $\operatorname{Im}Q(\tau)=0$，而[积分估计](../IntegratedFields/README.zh.md)使整段上 $\operatorname{Im} Q=O(\delta^2)$。左侧括号内的量趋于 $1$。这个计算不需要对近零的应力方向求角度。

## 位置的次阶极限

若 $J(\tau)/\delta\to a$，则[去程](../../SolitonClassification/Transverse/OutgoingHeight.lean)的 $Y_2/\delta$ 一致趋于零。[回程前半](../../SolitonClassification/Transverse/TransverseProfile.lean)取慢时间 $t=u\tau$，$0\le u\le1$，有

$$Y_2(u\tau)/\delta\ \longrightarrow\ -6\gamma a\,\sqrt{2w_0(u/\gamma)}/2,\qquad
w_0(t)=(2t-\gamma t^2)/3.$$

该极限包含折返点 $u=0$。[`Series.offset_limit`](../../SolitonClassification/Transverse/ThresholdMatching.lean) 给出了确定 $a$ 的充分条件。固定内层时间取极限后再取大时间极限，两次取极限的误差由 $C/(1+x)$ 控制。

## 接续证明

[折返点的局部极限](../InnerLaunches/README.zh.md)将反射点读数与极限轨道的横向量联系起来。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Transverse.TransversePathAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1362 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Transverse/TransversePathAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 1592 个声明，其中 1151 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
