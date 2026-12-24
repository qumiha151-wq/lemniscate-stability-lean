# 每个充分大的偶数拐点数都能实现

[`all_counts` 和 `every_large_even`](../../SolitonClassification/Spiral/EvenRotations.lean) · [完整证明索引](../RotatingFamily/README.zh.md)

对每个充分大的偶数 `N`，存在光滑、闭合、总转数为零的自由弹性膨胀解。膨胀系数为 1，旋转系数 `b>0`。曲线以最小正周期参数化，一个周期内的曲率零点恰有 `N` 个，全部单纯。曲线中心对称，恰好两次经过中心，且横截相交。任意反向相似像与原曲线像至多有有限个公共点。

令 `L` 为最小正周期的弧长，`A²` 为应力的最大模，`α` 为两次经过中心时的切线夹角。当 `N` 沿偶数趋于无穷时，可以同时实现

$$
 A\to\infty,\qquad
 \frac{L}{A}\to 2\sqrt{3\gamma}(1+1/\gamma),\qquad
 \frac{N}{A^2}\to\sqrt{3\pi/8},\qquad
 \alpha\to\pi/2,
$$

$$
 b\to0^+,\qquad b A^{2/3}\to
 -\frac{4(3\gamma)^{1/6}}{\pi} C_{\rm f}>0,\qquad C_{\rm f}\le-1/100.
$$

## 出发段为什么没有多余拐点

[紧区间正性](../CompactDeparture/README.zh.md)已经处理任意固定长度。要覆盖不断增长的剩余部分，写 `s=r³`、`δ=r⁻⁴`、`h=bδ`，在缩放后的三个坐标中减去瞬时平衡值

$$ y=(k/r-h,\ k'/r^2,\ F/r^3). $$

这样第三个方程中的常数驱动项恰好消去。记 `u` 为三个坐标之和，`Z` 为三对坐标之差的平方和。

* [两条微分不等式](../../SolitonClassification/Spiral/ShiftedEnergy.lean) 控制 `P=u²−Z/10−h²/100` 与 `J=Z−u²/10−h²/100`。向前推进时，正的 `P` 保持为正，`J` 的上界指数衰减。
* [尾部正性](../../SolitonClassification/Spiral/PositiveTail.lean) 利用已经证明的初始斜率估计，把 `J` 的初值控制在 `O(b²)`。所以从某个与射击编号无关的固定半径起，一直到出发截面，`J≤h²/100`。此时若 `k≤0`，直接的二次不等式给出 `P>0` 且 `u<0`。正的 `P` 使 `u` 不能变号，这与终端 `u>0` 矛盾。

由此得到整个出发段的正性。再用[回返计数](../InflectionCount/README.zh.md)，每个充分大的射击编号 `n` 对应 `N=2(n+1)` 个单纯拐点。[首次回返](../InfiniteFamily/README.zh.md)保证它们属于原始周期，[极限公式](../SharpRotation/README.zh.md)中的相位编号也可替换为真实拐点数。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Spiral.EvenRotationsAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1536 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Spiral/EvenRotationsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Spiral` 中 1615 个声明，其中 1215 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
