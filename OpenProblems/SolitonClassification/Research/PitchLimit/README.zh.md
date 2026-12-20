# 应力远离零点时的指数衰减

[周期支撑定理](../../SolitonClassification/Limits/SupportExponential.lean) · [任意尺度](../../SolitonClassification/Limits/FreeScalePitch.lean) · [原曲线定理](../../SolitonClassification/Limits/GeometricExponential.lean) · [核验记录](verification.json)

设曲率为 $k$，弧长变量为 $s$，伸缩和旋转系数为 $a,b$。记

$$
S(s)=\sqrt{\left(k(s)^2/2\right)^2+k_s(s)^2},\qquad H=\max_s S(s).
$$

固定 $\delta>0$。对每个非圆周期支撑解，只要 $S(s)\ge\delta H$ 处处成立，就有 $a>0$ 和

$$
\left|\frac ba\right|\le C_\delta\exp\!\left(-c_\delta\frac H{\sqrt a}\right).
$$

常数为正，仅依赖 $\delta$。**无须曲线在一个支撑周期后闭合。** 直接给定平面闭曲线时，方程中允许常平移速度。若采用 $a=1$ 或 $a^2+b^2=1$，还有

$$
\max\{|b|,|b/a|\}\le C_\delta\exp(-c_\delta H).
$$

这证明了[椭圆极限文稿](../HighStress/EllipticLimits.tex)第三节的结论。若相对应力下界趋于零，应使用[一般衰减定理](../Decay/README.zh.md)。指数上界本身不能推出 $b=0$。

## 证明思路

在[力的周期轨道](../../SolitonClassification/Limits/ForceCircuit.lean)上取慢弧长 $\tau=s/\sqrt H$，令 $w=S/H$，$r=H/\sqrt2$。沿应力方向和它的正交方向分解归一化的力，再把两个分量分别除以 $\sqrt w$。同时考虑原方向和反方向。反向时纵向坐标 $x$ 和相位 $\theta$ 变号，横向坐标 $y$ 保持不变，旋转系数换成 $-b$。记方向为 $\sigma=\pm1$。

对每个测试函数 $f$，引入两个线性泛函

$$
T_n(f)=\frac{\int \sqrt w\,w^{-n}(f_+-f_-)\,d\tau}{\int\sqrt w\,d\tau},
\qquad
B_n(f)=b\frac{\int \sqrt w\,w^{-n}(f_++f_-)\,d\tau}{\int\sqrt w\,d\tau}.
$$

积分均取一个支撑周期。分母归一化保证粗界与周期长度无关。由[相位回归](../../SolitonClassification/Limits/OrbitReturn.lean)，$w^{1-n}f$ 的全导数在一个周期上积分为零。对两个方向分别求导、相减，得到

$$
rT_n(\partial_\theta f)+T_{n+1}(L_{n+1}f)+B_{n+1}(R_{n+1}f)=0 .
$$

$L_m$ 和 $R_m$ 是[加权求导](../../SolitonClassification/Limits/OrbitBalances.lean)中与旋转系数无关和正比的两项。对不含相位的测试函数，另有 $T_n(L_nf)+B_n(R_nf)=0$，包括 $n=0$。

### 一个对数积分补回缺失的矩

把 $E=x^2+y^2+3a\gamma$ 与 $y$ 一起使用。由[精确相位平均](../MomentBound/README.zh.md)，

$$
\langle L_n(E^j y^k)\rangle=\tfrac23(n-1+j+k)xE^j y^k .
$$

当 $n\ge1$ 时，唯一不能除以该系数的情况是 $n=1,j=k=0$。此时 $\sigma\sqrt w\,d(\log w)/d\tau=-W$，其中 $W$ 的相位平均为 $2x/3$。故[对数积分](../../SolitonClassification/Limits/PeriodicIntegral.lean)给出 $T_1(W)=0$，从而[恢复缺失的一阶矩](../../SolitonClassification/Limits/MissingMode.lean)。这一步只需 $w>0$ 和周期性。

在 $n=0$ 时选 $y$，平均的纯伸缩项消失，而旋转项的平均是 $\gamma>0$。利用 $B_0(1)=2b$ 和[两种方向的恒等式](../../SolitonClassification/Limits/OrientationPair.lean)就能估计 $b$。

### 在频率的固定比例处停止

对单项式 $x^i E^j y^k f(\theta)$ 只需取 $i=0,1$。令 $A_n$ 表示在总次数至多 $6n+3$、$\|f\|_\infty\le1$ 时 $|T_n|$ 除以 $J^{n+1}$ 的上界，其中 $J$ 由[统一粗界](../../SolitonClassification/Limits/BoundedOrbit.lean)给出。每一阶都可从 $A_n=1$ 开始。对去掉相位平均的部分取一次周期原函数，再用上述公式恢复平均部分。Lean 验证了如下两步，其中 $K,K'$ 只依赖 $J$ 和固定振子。

- 当 $n\ge1$ 且 $(n+1)K\le r$ 时，[可取](../../SolitonClassification/Limits/NormalizedStep.lean) $A_n=A_{n+1}/2+4097|b|$。
- 在起点有 $r|b|\le K'(A_1+|b|)$，见[有限次迭代](../../SolitonClassification/Limits/GeometricTail.lean)。

从 $1+\lfloor r/(2K)\rfloor$ 阶向下迭代。当 $r$ 足够大，右侧含 $|b|$ 的项可以移到左侧，于是 $|b|\le 2^{-\lfloor r/(2K)\rfloor}$。最后用[全局比值界](../Pitch/README.zh.md)覆盖低应力区间。整个证明只使用有限次迭代，避免了逐阶构造修正函数及验证形式级数的收敛性。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.PitchLimitAudit`。本组 35 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 608 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/PitchLimitAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 3158 个声明，其中 2441 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
