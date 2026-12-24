# 回返初段的应力增长与横向匹配

[`Frame.Budget.lower`、`Frame.Budget.tail`](../../SolitonClassification/Spiral/StressMatching.lean) · [旋转解的分步证明](../RotatingFamily/README.zh.md)

## 改用变换后的位置

在放大时间上取支撑系统的两个系数为 `a,ab`，实际出发弧中 `a=R⁻⁴`。记支撑变量为 `(k,v,P,G)`，其中 `P=−F`。记应力幅值 `m=√(k⁴/4+v²)`，`r=√m`。在 `m>0` 处定义

$$ U=k/r,\quad V=v/m,\quad u=U^2/2,\quad X=uG+VP,\quad Y=uP-VG. $$

`X,Y` 是变换后的位置在应力方向及其正交方向上的分量。这样，回到中心仍等价于 `X=Y=0`。

* [移动参考向量的校正项](../../SolitonClassification/Spiral/MovingStressFrame.lean) 沿用极限问题的多项式 `ψ,χ`，允许参考向量也在运动。
* [真实解的投影方程](../../SolitonClassification/Spiral/RotatingProjections.lean) 完全从支撑方程得到，无需先选择振荡相位。
* [两个导数恒等式](../../SolitonClassification/Spiral/RegularDrift.lean) 取 `J=rY`，`H=−mX`，则

$$ (J-\psi/m+aU)'=ab\,ru+E_J/m^2, $$
$$ (H-\chi/r)'=(2X^2+Y^2)/3-am(u+bV)+E_H/r^3. $$

误差分子由多项式给出。固定 `M≥2` 后，在 `|b|≤1`，`P²+G²≤M²`，`|am|≤M` 的范围内有共同上界 `C`。新的主项只含 `ru`，它在零应力处也连续。

## 估计在什么条件下成立

在上述范围内，若另有 `P²+G²≥1/4` 以及 `|am|≤1/100`，且开始时 `H(s)>M(100C+1)+2C`，则在整个区间内

$$ M m(t)\ge M(100C+1)+(t-s)/24. $$

对于满足共同上界条件且 `x≤D m(x)` 的任意区间 `[s,t]`，`s,D>0`，有

$$ \left|J(t)-J(s)-ab\int_s^t ru\,dx\right|
          \le C(D^2+2D)/s. $$

最后一个估计允许终点任意远。将它用于具体的长弧还需验证区间假设。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Spiral.StressMatchingAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1490 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Spiral/StressMatchingAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Spiral` 中 782 个声明，其中 575 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
