# 从闭曲线的自由弹性流到材料平衡式

[原稿第 2 节](../LongChords/MacroscopicPhase.md) · [标架换元](../FrameConstants/README.zh.md) · [局部平衡证明](../../LengthGrowth/LongChords/MaterialBalance.lean)

## 几何代入

对实际正则闭曲线 $\gamma$，以 $G=|\gamma_x|$ 记材料速度因子，$F=k_{ss}+k^3/2$ 记物理力。[`Geometry.sample`](../../LengthGrowth/LongChords/PhysicalFrame.lean) 取
$$
 \rho=G/K,\quad u=k/K,\quad p=k_s/K^2,\quad f=F/K,\quad \varepsilon=K^{-2}.
$$

`component` 对位置使用同一个平移原点。`projected`、`aligned` 表明所得两坐标的应力正是物理应力除以 $K^2$。换元后的长度为 $L/K$，正则化质量为 $E/K^3+\varepsilon^2 L/K$，耗散为 $\int F^2\,ds/K^3$。

## 一致估计

[`Annular.bounds`](../../LengthGrowth/LongChords/PhysicalAnnulus.lean) 只使用长度与应力在一个周期上的上下界。设归一化上界是 $M$，下界是 $0<c\le 1$。取 $A=1+2M+M^2$，再用[标架的统一常数](../FrameConstants/README.zh.md)。`ready` 证明所需的两个小量条件在 $K\to\infty$ 时自动成立。

## 任意端点的平衡式

`current_eq` 把标量通量还原成 $(k_s F-kF_s)/K^3$。对实际法向自由弹性流，`balance_point` 和 `balance` 证明
$$
 b_t=\partial_x\!\left(\frac{k_s F-kF_s}{K^3}\right)-h,\qquad
 \frac{d}{dt}\int_0^x b=\left[\frac{k_s F-kF_s}{K^3}\right]_0^x-\int_0^x h .
$$
这里 $b=\rho(u^2/2+\varepsilon^2)$，$h=\rho(f^2-\varepsilon uf)$。时间导数在 $t>0$ 使用，端点 $x$ 可以是任意实数。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.MaterialBalanceAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 238 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/MaterialBalanceAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 2237 个声明，其中 1596 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
