# 从中心出发的两侧初始斜率

[`boxes`、`Box.entry` 和 `Box.project`](../../SolitonClassification/Spiral/ShootingFaces.lean) · [旋转解的分步证明](../RotatingFamily/README.zh.md)

把膨胀系数取成 1，旋转系数记作 `b`。从中心出发，初始曲率为零，初始曲率导数为 `c`。设 `p,q` 为位置的法向、切向分量，令 `F=-p-bq`，`G=q-bp`。所用的四个实变量满足

$$ k'=v,\quad v'=F-k^3/2,\quad F'=kG-b,\quad G'=1-kF. $$

1. [局部连续依赖](../../SolitonClassification/Spiral/LocalTrajectories.lean) 只在给定轨迹附近取导数界。[带参数的全局解](../../SolitonClassification/Spiral/UniformSupport.lean) 允许两个系数同时趋于零，极限仍由同一组变量描述。
2. [初始区间](../../SolitonClassification/Spiral/CenterLaunch.lean) 在任何固定的 `[0,T]` 上，把 `|k|,|v|,|F|,|G-s|` 控制在 `K m` 内，其中 `m` 同时控制 `|b|,|c|` 且充分小。若 `σc=ε>0`，`|σ|=1` 且 `|b|T²≤ε/4`，则 `G≥s/2`，`σv>ε/2`，`σk≥0`。
3. [两侧斜率](../../SolitonClassification/Spiral/ShootingFaces.lean) 取 `L≥1000`、`T=L³` 和 `0<q≤10⁻¹²`，此处 `q` 作为小阈值使用。存在 `A,K>0`，使得对 `|b|,|c|≤A`，在 `s=T` 处的四元组

$$ y=(k/L,v/L^2,F/L^3,G/L^3-1) $$

满足 `W≤q²/10⁶`。这里 `u` 为前三项之和，`Z` 为它们两两差的平方和，`W=u²+Z+y₄²`。在第二步的符号条件下，还有

$$ \sigma u>0,\qquad u^2-Z/10000\ \ge\ \tfrac12(\varepsilon/(4L^2))^2. $$

这一结论控制固定区间的末端。它尚未给出中心回返。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Spiral.ShootingFacesAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1454 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Spiral/ShootingFacesAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Spiral` 中 209 个声明，其中 158 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
