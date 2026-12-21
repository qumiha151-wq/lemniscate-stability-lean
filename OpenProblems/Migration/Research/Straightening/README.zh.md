# 角宽受控时的耗散下界与拉直速度

对[周期曲线](../EnergyBarrier/README.zh.md)，设位移为 $(P,0)$，角宽为 $d<\pi$，记 $c=\cos(d/2)$，弯曲能量为 $E$，长度为 $L$。以下积分用弧长元，$F=k_{ss}+k^3/2$。

[`Slice.norm_gap`](../../Migration/Carrier/CurvatureGap.lean) 给出

$$
 \|F\|_2 \ge \frac{16\sqrt2\,c^3}{P^2}\sqrt E .
$$

## 全周期积分消去变号问题

令 $\alpha$ 为角度区间的中点，$p=k_s$。取一个定义在整个周期上的乘子

$$
 \psi=\cos(\theta-\alpha)/c-1,\qquad
 H=2\psi p-\psi_\theta k^2.
$$

[直接求导](../../Migration/Carrier/GlobalMultiplier.lean)得 $H_s=k^3+2\psi F$，且 $0\le 2\psi\le EL/(8c)$。为使三次方同号，取

$$
 q_\varepsilon(u)=u/\sqrt{u^2+\varepsilon^2},\qquad \varepsilon>0.
$$

由 $q_\varepsilon'\ge0$、$u^2q_\varepsilon'(u)\le\varepsilon$ 和[三次方逼近](../../Migration/Carrier/SmoothSign.lean)得到[逐点估计](../../Migration/Carrier/SignedCurrent.lean)

$$
 |k|^3\le (q_\varepsilon(k)H)_s+
 \frac{EL}{8c}|F|+\varepsilon(k^2+|p\psi_\theta|).
$$

积分后第一项由周期性消去，误差项随 $\varepsilon\downarrow0$ 消失。证明允许任意多个曲率零点。把[上界](../../Migration/Carrier/GlobalCube.lean)和两次柯西不等式给出的[下界](../../Migration/Carrier/CubicLower.lean)合起来，

$$
 (2E)^3\le L\left(\int |k|^3\right)^2,\qquad
 \int |k|^3\le \frac{EL}{8c}\sqrt L\,\|F\|_2 .
$$

代入 $cL\le P$ 即得所述耗散下界。

## 同一次演化的四个极限

设位移固定、角宽和能量连续，正时间满足 $E'=-\|F\|_2^2$，初值满足[屏障的两个严格条件](../EnergyBarrier/README.zh.md)。取 $D<\pi$ 满足 $B(D)=PE(0)$，记 $L_*=P/\cos(D/2)$。[`Slice.History.geometry`](../../Migration/Carrier/CellStraightening.lean) 给出

$$
 E(t)\le E(0)e^{-512\cos^6(D/2)t/P^4},\quad
 d^2\le EL_*/2,\quad
 0\le L-P\le EL_*^2/16,\quad
 P\sup |T-1|^2\le EL_*^2/2 .
$$

这里把平面视为复数，$1$ 是水平单位向量。[`Slice.History.limits`](../../Migration/Carrier/StraightLimits.lean) 证明能量和角宽趋于零、长度趋于 $P$、切向量一致趋于水平。该定理从给定演化及耗散律出发。

## 接续证明

[自由流的耗散与拉直](../FrozenStress/README.zh.md)从位置、切向量和法向速度推出能量耗散，再得到全部极限。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.StraighteningAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 90 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/StraighteningAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier` 中 994 个声明，其中 766 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
