# 截断轮廓的残差与两端速度

[`Cut.signed_residual`](../../LengthGrowth/TwoEnds/SignedResidual.lean) 证明了[手稿式 (3)](../RotatingFront/AllTurning.md) 的第一行。对于任意 $R\ge2$ 和 $m,l\ge R/2$，令 $K$ 为区间 $[-m,l]$ 上的拼接轮廓，左右长度都以 $\omega$ 的速度增长。存在仅依赖轮廓的 $C>0$，使得

$$
\|\mathcal B(K)-K_\tau\|_{L^2(-m,l)}
+\max\{|G[K](l)+\omega|,\ |G[K](-m)-\omega|\}
\le C e^{-R/512}.
$$

[时间导数](../../LengthGrowth/TwoEnds/SignedMotion.lean)按固定的有符号坐标计算。负半轴反射后，残差和漂移都变号。[平方积分分解](../../LengthGrowth/TwoEnds/SignedIntegral.lean)把整段积分精确写成两个非负半轴上的积分之和，并证明可积性。所用指数是一个方便的统一取值，未追求最优。

## 控制线性化系数的通用引理

将轮廓 $u$ 的状态记作 $z(u)=(u,u',u'',G[u])$。对一侧长度 $A\ge1$，以 $K_A$ 和 $U$ 分别表示截断轮廓和原轮廓。

1. [`state_change` 和 `state_ball`](../../LengthGrowth/TwoEnds/StateComparison.lean) 证明两种状态落在同一紧球内，且在 $[0,A]$ 上的距离至多为 $C e^{-A/128}$。
2. [`observable`](../../LengthGrowth/TwoEnds/CoefficientClass.lean) 将同样的估计传给任意固定的 $C^1$ 函数 $F$。证明用的是紧凸球上的 Lipschitz 估计，因此不必逐项展开多项式。
3. 若 $F(1,0,0,-\omega)=0$，[`clipped_estimates`](../../LengthGrowth/TwoEnds/ClippedTail.lean) 证明把 $F(z(U))$ 换成 $\chi_A F(z(U))$ 仍保留上述指数。即使把差乘上 $e^{x/256}$，仍有 $C e^{-A/256}$ 的界。

这组引理控制标量系数。[空间算子估计](../OperatorEstimate/README.zh.md)把局部项、积分项和原点迹合在一起，给出式 (3) 第二行的单侧估计。[整段定理](../SignedComparison/README.zh.md)用同一个常数控制两行。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.SignedEstimateAudit`。本组 12 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 879 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/SignedEstimateAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 1187 个声明，其中 887 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
