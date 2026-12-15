# 从归一化角度还原每一段的几何条件

每段使用独立的参数 $\sigma\in[0,1]$，真实的反向时间为 $s=S\sigma$。角度采用带端点插值的切比雪夫展开，空间仍用奇数傅里叶频率。[光滑性与对称性](../../../Migration/ArcPathSmooth.lean)给出时间、空间联合光滑，以及 $f(\sigma,x+\pi)=-\pi-f(\sigma,x)$。这保证周期性。若再检查每个时刻角度都不恒定，就得到先前几何定理使用的 [AngularPiece](../../../Migration/ArcPathNormalize.lean)。

归一化的好处在于时间导数恰好消去误差界中的区间长度，例如

$$
S\left|\frac{d}{ds}r(s/S)-r(s/S)M(s/S)\right|
=\left|r'(\sigma)-S r(\sigma)M(\sigma)\right|.
$$

该等式在两个端点也成立。[角度的四项检验](../../../Migration/ArcPathSlice.lean)再配上曲率、三阶导数和能量上界，就可以逐时刻应用原函数估计。对半径 $r$ 与高度 $z$，只需在单位区间检查两个一元方程。高度速度可以使用未修正角度在 $x=0$ 的数据，附加的误差上界是 $15S\,2^{28}\delta$，只在起始段非零。

[Control.check](../../../Migration/ArcPathFinal.lean)把这些检验汇总为早先的逐段条件。它没有假定任何数值积分器是正确的。仍需为全路径提供符合条件的具体数据。
