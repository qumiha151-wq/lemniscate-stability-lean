# 非圆闭合自相似解的旋转率有统一上界

[三页中文导读源稿](Guide.zh.tex) · [六页英文证明](Pitch.tex) · [平面闭曲线定理](../../SolitonClassification/Pitch/Theorem.lean) · [核验记录](verification.json) · [复算步骤](README.md)

对 [Miura 与 Wheeler 第 1.2 节](https://arxiv.org/html/2404.12619v3#S1.SS2) 的自由弹性流自相似分类问题，设膨胀率为 $a$，旋转率为 $b$。对每条闭合自相似解都有 $a>0$。除圆及其多重覆盖外，统一有

$$
                         |b|\le10^{128}a .
$$

这个数值很粗。它独立于长度、曲率大小、转数、自交次数和重复覆盖次数。允许平移，无需接近任何特定图形。只要支撑数据周期性重复，平面上的图形即使因转角为无理数倍而不闭合，也适用同一估计。

## 为什么可以省去原来的极限分析

令 $v=k'$，$u=k^2/2$，$F,G$ 分别表示相似运动速度的负法向分量与切向分量。改变尺度使 $u^2+v^2$ 的最大值为 1。

1. [有符号的导数](../../SolitonClassification/Pitch/Moments.lean)给出一个满足 $G=kv/2$ 的点，首先控制单位长度内的 $G$。
2. [两个多项式恒等式](../../SolitonClassification/Pitch/Maximum.lean)控制整个周期上的 $D=uG-vF-bk$。
3. 借助 $D'=au-F^2$，[另一组导数估计](../../SolitonClassification/Pitch/Angular.lean)推出，若旋转相对过快，同一个量在两点间的变化必然超过端点容许范围。

该证明替代早期[高应力研究稿](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/research/remaining-open-problems/OpenProblems/SolitonClassification/Research/HighStress/UniversalPitch.md)中关于统一比值上界的部分。早期稿中的其他渐近性质需要单独核验。此结论没有列出允许范围内的所有解。

Lean 4.33.1 独立内核回放核查了 32 个模块的 760 个安全条目，零跳过、零项目公理。
