# 相位平均与任意阶矩估计

[平均后的精确系数](../../SolitonClassification/Limits/EulerTransport.lean) · [一次求导的统一界](../../SolitonClassification/Limits/TransportBound.lean) · [周期原函数](../../SolitonClassification/Limits/UniformPrimitive.lean) · [核验记录](verification.json)

这里构造[椭圆极限文稿](../HighStress/EllipticLimits.tex)第三节所需的估计。把求导转到测试函数上，可以同时处理所有阶数。[周期积分与有限次迭代](../PitchLimit/README.zh.md)将这里的估计用于实际轨道，给出与周期长度无关的指数衰减。

## 选取两个以相同比例变化的量

用 $U=M^2$ 和 $V$ 表示从波峰起算的四次振子，$\gamma$ 为 $U$ 的平均。取 $0<a\le1$，用 $x,y$ 表示与相位无关的两个归一化坐标。令

$$
E=x^2+y^2+3a\gamma,\qquad Z=xV+yU,\qquad W=ZV .
$$

把旋转系数为零的向量场记作 $D_0$，固定慢变量，沿快相位取平均。由[四次振子的矩](../../SolitonClassification/Limits/TiltAverages.lean)得到

$$
\langle W\rangle=\tfrac23x,\qquad
\langle D_0 E\rangle=\tfrac23 x E,\qquad
\langle D_0 y\rangle=\tfrac23 x y .
$$

因此对 $L_n=(n-1)W+D_0$，所有非负整数 $n,j,k$ 都有

$$
\langle L_n(E^j y^k)\rangle=\tfrac23(n-1+j+k)xE^j y^k .
$$

这个系数在 $n=0$ 且 $j+k=1$ 时消失。选 $y$ 为测试函数时，旋转项恰好只剩 $U$。另一个零点为 $n=1,j=k=0$，相应的 $x$ 可由 $W$ 取平均得到。

## 为什么能控制任意阶

只测量 $x^iE^j y^k f$，其中 $i=0,1$，$f$ 为任意连续周期函数。若乘法产生 $x^2$，立刻用 $E-y^2-3a\gamma$ 替换，[每次乘以 $x$ 的代价至多为五](../../SolitonClassification/Limits/MomentCoordinates.lean)。这避免了展开高次幂。

设线性泛函 $T$ 在次数不超过 $N+2$ 的这些单项式上满足 $|T(x^iE^j y^k f)|\le D\|f\|_\infty$。若 $i+j+k\le N\le6n+6$，对[纯伸缩项和旋转项](../../SolitonClassification/Limits/MomentTransport.lean)分别有

$$
|T(L_n(x^iE^j y^k f))|\le512(n+1)D(\|f\|_\infty+\|f'\|_\infty).
$$

对旋转项，公式中的 $L_n$ 换为旋转系数的乘子。Lean 中允许把 $f'$ 替换为任意独立的连续周期系数。对零均值部分取周期原函数时，两个范数的和由原函数所对应的未减均值函数的一致范数乘 $2P+2$ 控制，$P$ 是振子周期。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.MomentBoundAudit`。本组 17 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 574 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/MomentBoundAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 2733 个声明，其中 2112 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
