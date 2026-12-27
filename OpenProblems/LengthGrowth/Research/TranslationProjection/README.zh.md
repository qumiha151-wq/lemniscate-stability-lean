# 用振子矩递推得到角度投影

[原稿第 4 节](../LongChords/MacroscopicPhase.md) · [振子](../WindingPeriod/README.zh.md) · [角度测试的 Lean 证明](../../LengthGrowth/LongChords/TranslationProjection.lean)

原稿的投影等式只需要连续线性泛函在两个角度函数上消失。这里给出直接的一致逼近证明，不需要求解端点退化的微分方程。

设 $x=\cos\theta,\ w=-\sin\theta$，令
$$
 \mathcal Lh=(5x^2-3)h-12xw\,h'-4x^2h''.
$$
对所有整数 $n\ge 0$，`Jet.first_coeff` 和 `Jet.second_coeff` 逐项验证
$$
 \mathcal L(x^n)=(2n+1)\big((2n+5)x^{n+2}-(2n+3)x^n\big),
$$
$$
 \mathcal L(x^nw)=(2n+3)w\big((2n+7)x^{n+2}-(2n+1)x^n\big).
$$
两式包含 $x=0$。`Jet` 记录角度方向的前两阶导数，允许沿变速转动的标架作链式求导。

## 两个常数的来源

在标准振子 $U$ 上置 $x=U^2/2$，$M_n=\int_0^{P_0}x^n\,ds$，$b=M_1/P_0$。对周期函数 $UU'x^n$ 的导数积分，[`recurrence`](../../LengthGrowth/LongChords/RotorMoments.lean) 得到
$$
 (2n+1)M_n=(2n+3)M_{n+2}.
$$
两行角度测试的矩分别是 $M_{n+1}$ 和 $M_n-M_{n+2}$。据此，每个偶多项式减去它在相应权重下的平均值，都落在对应行的线性张成中，第二行还要乘以 $w$。

[`close`](../../LengthGrowth/LongChords/EvenApproximation.lean) 对递推 $p_0=0,\ p_{n+1}=p_n+(x^2-p_n^2)/2$ 验证 $0\le x-p_n\le2/(n+2)$。用它在 $[0,1]$ 一致逼近 $x$，两种加权平均分别为
$$
 \frac{M_2}{M_1}=\frac1{3b},\qquad
 \frac{M_1-M_3}{M_0-M_2}=\frac{3b}{5}.
$$
第一行再加上 $\mathcal L(1)=5x^2-3$。因此 `Moments.translation` 对每个 $\delta>0$ 构造两项测试，其像在闭半圆上分别以至多 $\delta$ 的一致误差逼近
$$
 5xw-3bw,\qquad 5x^2-2-3bx .
$$
这给出投影所需的两个测试方向。将有限频率的三次曲率恒等式传递到极限是单独一步。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.TranslationProjectionAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 247 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/TranslationProjectionAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 2550 个声明，其中 1780 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
