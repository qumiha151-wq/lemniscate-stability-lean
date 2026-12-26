# 从 Frenet 方程到有限频率的平均估计

[局部弧长原稿](../LongChords/MacroscopicPhase.md) · [长度原稿](../LongChords/LengthRecovery.md) · [Lean 证明](../../LengthGrowth/LongChords/FiniteFrame.lean)

## 一次求导给出局部弧长界

在弯曲坐标中记 $g=d\sigma/dy$，$e=u^2/2$，$m=g(e+\epsilon^2)$，$\epsilon u_y=gp$。取 $0<c\le1\le K$ 使 $c\le\sqrt{e^2+p^2}$，$|u|,|p|\le K$。设
$$
 t=(c-u^2)_+,\qquad B=\operatorname{sign}(p)\,u\,t^2.
$$
在 $p=0$ 附近 $u^2>c$，故 $B$ 恒为零。在截断边界，正部的平方可微。于是 $|B|\le K$ 且
$$
 \epsilon B_y=g|p|t(t-4u^2),\qquad
 c^3g\le14Km+\epsilon B_y.
$$
[`Mass.Density.interval`](../../LengthGrowth/LongChords/LocalMass.lean) 在任意区间上积分，得到
$$
 c^3\int_I g\le14Km |I|+2\epsilon K.
$$
这同时给出平均尺度 $h\ge\epsilon$ 时的统一上界，以及总弧长至少为 $c$、$4\epsilon K\le c^4$ 时的 $m\ge c^4/(28K)$。不需等长分段。

## 位置、速度和误差

[`Frenet.Axis`](../../LengthGrowth/LongChords/FiniteFrenet.lean) 表示固定时刻的一个实坐标分量。$W=eT+pN$，$S=|W|$，$J$ 为逆时针直角旋转。`dw`、`dj` 给出 $W_y=gfN$ 及旋转后的恒等式。`exact_tangent` 与 `exact_velocity` 从这些公式、切向速度的选取和密度关系推出
$$
 X_y=mW/S^2+\epsilon(-uJW/S^2)_y+R,\qquad
 X_t=q X_y+U_0+\epsilon(U_1)_y.
$$
这里 $X_t$ 对应速度 $-fN+vT$，$q=H/m$。$R,U_0,U_1$ 都有显式定义。

[`v_slope`、`r_bound`、`u0_bound`、`u1_bound`](../../LengthGrowth/LongChords/StressMajorants.lean) 用 $r=A g(|f|+\epsilon)$ 统一控制 $(mW/S^2)_y,R/\epsilon,U_0,U_1$。$A$ 只依赖统一界。`prepay` 验证 $r^2\le g\,a$，其中 $a=2A^2g(f^2+\epsilon^2)$。`budget` 与 `variation` 估计 $\int a$ 和 $\int|q_y|$。

## 与极限证明的连接

`Axis.frame` 构造 [`Frame`](../../LengthGrowth/LongChords/FrameError.lean) 的全部字段。`Frenet.limits` 将各时刻的 `Axis`、速度与位置的时间关系及能量条件 `Regime` 组装成 `Sequence.Limit`，供[长度换元定理](../CoordinateLength/README.zh.md)使用。

`Axis` 明列密度、切向规范、$q_y$ 的方程、空间周期性与统一界，包含对 $m$ 及其倒数的控制。`Regime` 另需能量收敛及耗散微分不等式。本组处理这些数据下的有限频率估计。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.FiniteFrameAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 195 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/FiniteFrameAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 1234 个声明，其中 859 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
