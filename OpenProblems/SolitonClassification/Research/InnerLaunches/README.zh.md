# 从实际折返点到整条极限轨道

把[实际闭曲线](../DiameterTheorem/README.zh.md)的去程折返点移到内层时间 $x=0$。沿用 $D=R^3$、$\delta=R^{-2}$，物理弧长为 $s=D+x/R$。取状态

$$\left(K,V,p,g\right)=\left(k/R,\ k_s/R^2,\ -F/R^3,\ G/R^3\right).$$

[精确方程](../../SolitonClassification/Transverse/InnerState.lean)给出

$$K'=V,\quad V'=-K^3/2-p,\quad p'=-Kg,\quad g'=\delta^2+Kp.$$

## 提取轨道

[折返点状态](../../SolitonClassification/Transverse/TinyPast.lean)有统一界，且 $K+V-p=q>0$。初值收敛子列总是存在。由支撑方程的[连续依赖](../../SolitonClassification/Transverse/InnerWindow.lean)，固定内层时间后取极限，得到 $\delta=0$ 的整条轨道。驱动力的模为一，负半轴上的三个小坐标有统一界，详见 [`LaunchData.small`](../../SolitonClassification/Transverse/FrozenModel.lean)。

## 横向量的换算

令 $A_f=\sqrt{(K^2/2)^2+V^2}$。实际轨道上的[精确换算](../../SolitonClassification/Transverse/ImpactIdentity.lean)为

$$\frac{J(\delta^2x)}{\delta}=
\frac{(K^2/2)p-Vg}{\sqrt{2A_f}}.$$

[`Series.matching_limit`](../../SolitonClassification/Transverse/ImpactLimit.lean)证明，若极限轨道的横向极限为 $C_{\rm f}$，则实际曲线的反射点读数收敛到 $C_{\rm f}/\sqrt 2$。右侧系数来自 $r=\sqrt{2|W|}$ 的归一化。

## 接续证明

[唯一进入轨道](../IncomingCone/README.zh.md)验证了正分支条件和极限的负号。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Transverse.InnerLaunchesAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1393 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Transverse/InnerLaunchesAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 1701 个声明，其中 1242 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
