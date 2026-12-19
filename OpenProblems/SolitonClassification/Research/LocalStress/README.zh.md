# 法向载荷迫使附近出现应力

[局部定理](../../SolitonClassification/Limits/LocalStress.lean) · [全局半径界](../Radius/README.zh.md) · [研究稿中的公式 (2)](../HighStress/EllipticLimits.tex) · [核验记录](verification.json)

设闭合自相似曲线以相似中心为原点，$D=a+ib$ 是膨胀和旋转的生成元。取 $a=1$ 或 $|D|=1$，并假设曲率不恒定。记

$$
F=k''+k^3/2,\qquad |S|=\sqrt{k^4/4+(k')^2},\qquad r=|D X(s)|.
$$

给定任意 $\theta,\varepsilon>0$，都存在只依赖它们的 $\mu,R>0$。只要 $r\ge R$ 且 $|F(s)|\ge\theta r$，就存在 $u$ 满足

$$
|u-s|\le\varepsilon r,\qquad |S(u)|>\mu r^2 .
$$

在 $|D|=1$ 时，$r$ 就是点 $X(s)$ 到相似中心的距离。因此对原稿中的每个固定相对半径，都有与曲线无关的正下界 $\sqrt{\mu}$。点 $s$ 可以任取，无需选在最远处。

## 证明

1. [重新缩放](../../SolitonClassification/Limits/LoadScale.lean)使 $c^3r=4/5$。位置关于弧长为 1-Lipschitz，$|D|$ 一致有界。[缩小窗口](../../SolitonClassification/Limits/ForceWindow.lean)后，窗口内的载荷平方处处在 $[1/2,1]$ 内。
2. 假设窗口内的应力过小。给应力截断到上界 $M$，再减去到中心的距离乘以一个常数。[取最大值](../../SolitonClassification/Limits/Window.lean)得到一个点和一个尺度。最大点和窗口中心所需的两个邻域都在窗口内，截断在这两个邻域内不起作用。
3. 对最大点用[应力估计](../../SolitonClassification/Radius/Contact.lean)限制尺度，对中心点用同一尺度排除大的法向力。整个论证只使用窗口里的界。

## 核验

在 [SolitonClassification](../../) 下运行 `lake build SolitonClassification.Limits.LocalStressAudit`。本轮 6 个模块无警告，依赖图含 220 个模块。[公理核查](../../SolitonClassification/Limits/LocalStressAudit.lean)覆盖所导入的 `ClosedSimilarity.Limits` 中 331 个声明，其中 231 个定理。只允许 `propext`、`Classical.choice` 和 `Quot.sound`。

[局部化改动的复核](dependencies.json)覆盖原有的半径、旋转率衰减和极限定理。`Patch.bounded` 现在只要求区间内的上界。源码或依赖对象改变时重编译，哈希一致的模块沿用此前的编译结果。早期的独立回放记录对应当时的源码。
