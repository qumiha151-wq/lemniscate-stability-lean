# 自由弹性流可以指定初始长度

在已经取得一个严格迁移例子的前提下，下面的推导给出相同的间隔倍数、任意指定的正初始长度和一条水平分隔线。

## 从位置函数核对速度方程

[`Gap.Evolution`](../../Migration/Carrier/NormalMotion.lean)在闭时间区间上要求光滑的周期正则曲线，在开时间区间上逐点要求纯法向速度。曲率、法向量与弹性力使用项目原有的[运动学定义](../../Migration/CurveKinematics.lean)。自由流的法向标量速度为 $-F$，其中 $F=k_{ss}+k^3/2$。

取 $c>0$，$|u|=1$ 和平移向量 $o$。对流 $X$ 定义

$$
 Y(t,x)=o+c u X(t/c^4,x).
$$

[从空间导数直接计算](../../Migration/Carrier/ForceSimilarity.lean)得到

$$
 N_Y=uN_X,\qquad k_Y=c^{-1}k_X,\qquad F_Y=c^{-3}F_X.
$$

[时间链式法则](../../Migration/Carrier/ElasticClock.lean)又给出 $Y_t=c^{-3}u X_t$。所以 $Y$ 保持自由流方程，原来的终止时间 $T$ 对应于 $c^4T$。[两端切片](../../Migration/Carrier/MotionSimilarity.lean)、[正则性、无自交和能量](../../Migration/Carrier/EmbeddedSimilarity.lean)都由同一变换处理。

## 保持倍数并固定分隔线

[方向间隔和长度](../../Migration/Carrier/GapSimilarity.lean)同乘 $c$，故比值不变。若原分隔线为 $\operatorname{Re}(\overline v z)=r$，取

$$
 u=-i\overline v,\qquad o=icr .
$$

[同一次变换](../../Migration/Carrier/HorizontalPlacement.lean)将它送到横轴。令 $c=L/L(X(0))$。[`Gap.free_prescribe`](../../Migration/Carrier/PrescribedLength.lean)给出初始长度恰为 $L>0$ 的流。若原间隔超过初始长度的 $B$ 倍且具有所述分隔线，则新曲线初始处处在横轴上方，终止时处处低于 $-BL$。因此，一旦可以实现任意倍数，在固定初始长度下也能超过任意给定距离。

## 稿件中尚需提供的输入

[`Gap.free_from_slices`](../../Migration/Carrier/FreeFromSlices.lean)将上述推论接到[初末曲线的估计](../GapTransfer/README.zh.md)。需要给出同一条流在时间带上的正则性与速度方程、正时间联合光滑性、初始侧的位置与一阶导数估计、终止侧的单向距离控制，以及参考曲线的严格间隔。它不要求二阶导数误差估计或初始能量增长。[重启后的原方程](../../Migration/Carrier/RestartLaw.lean)与原始末端切片也已核验。

这里没有推出满足全部输入的流的存在性。[长度惩罚问题](../../../PenalizedMigration/Research/Simple/README.zh.md)有独立的系数缩放条件。

## 带惩罚项的方程

[惩罚流项目](../../../PenalizedMigration/Research/UniformPenaltyScaling/README.zh.md)证明了系数的变换和可选初始长度的充分条件。

## 接续证明

[简单闭曲线的切线转数](../Turning/README.zh.md)从嵌入性直接推出转数为正一或负一。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.FreeScalingAudit`。本组 12 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 155 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/FreeScalingAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier` 中 1605 个声明，其中 1211 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
