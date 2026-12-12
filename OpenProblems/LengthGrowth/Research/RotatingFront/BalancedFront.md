# 旋转剖面的存在性与积分平衡

[主定理](../../LengthGrowth/ActualFlow/ShortBalanced.lean) 现在没有数值表、轨道族或谱估计等外部前提。它给出了长度增长构造所需的实线剖面。闭曲线随时间演化的偏微分方程仍需另行形式化。

剖面满足

$$
 k'=p,\quad p'=F-k^3/2,\quad F'=kG+\omega,\quad
 G'=1/2-kF,\qquad 0<\omega<1/8.
$$

$k,F,G$ 是奇函数，$p$ 是偶函数。曲率恰有三个简单零点 $-r,0,r$，其中 $5/2<r<21/8$。从弧长 48 起有

$$
 \max(|k-1|,|p|,|F-1/2|,|G+\omega|)
 \le 1.2\cdot10^{-5}e^{-(s-48)/5}.
$$

**为什么这条剖面有用**　记 $J=F^2-kF/2-(k^2-1)/4$。对任意解，直接求导就得到

$$
 J=\left(pF+\frac{1-k^2}{2}G-\omega k\right)' .
$$

因此从 $0$ 到 $S$ 的积分趋于 $-\omega$，从 $-S$ 到 $S$ 的积分趋于 $-2\omega$。这两个极限说明了剖面对长度演化中积分项的贡献。证明只用到初值、对称性和两个端点的极限。

**哪些计算真正进入了证明**　整数列表给出一条近似轨道和两个初值方向。Lean 对每段检查有符号系数区间、运动方程和变分方程的残差，检查相邻段端点完全一致，随后才应用解析比较定理。Python 可用于重新寻找数据，验证定理时无需运行它。核验有限数据使用 Lean 内核归约。全定理的公理依赖仅有命题外延、经典选择和商类型的标准公理。

## Theorem and proof map

The theorem `LengthGrowth.RotatingFront.exists_balanced_front` has no hypotheses. It includes the earlier interface [Matching.Front](../../LengthGrowth/ActualFlow/RotatingCertificate.lean), an explicit interval for the positive zero, and two flux limits. The estimates on the initial slope and frequency are both within $10^{-13}$ of the specified dyadics. The result proves the spatial part of the construction in [ShortShooting](ShortShooting.md). The evolution arguments in [Part II](LogarithmicClosedFlow.md) and [Part III](AllTurning.md) remain separate.

1. [ShortConcrete](../../LengthGrowth/ActualFlow/ShortConcrete.lean) imports the eight coefficient files and proves all 64 tests and all 63 joins. The endpoint and midpoint checks are separate. [ShortRaw](../../LengthGrowth/ActualFlow/ShortRaw.lean) and [ShortFinish](../../LengthGrowth/ActualFlow/ShortFinish.lean) connect these finite checks to polynomials.
2. [ShortMiddle](../../LengthGrowth/ActualFlow/ShortMiddle.lean) proves the middle-digit identity for signed coefficients. For each scaled residual $P$ of degree at most 168, set $P^*(X)=X^{168}P(1/X)$. The coefficient of degree 168 in $\sum PP^*$ is the total squared coefficient mass. The sum has at most eight products and each $P$ has coefficient absolute sum at most $2^{411}$. The bound $8(2^{411})^2<2^{831}$ ensures that rounding after division by $(2^{832})^{168}$ recovers the desired digit modulo $2^{832}$.
3. [ShortScaled](../../LengthGrowth/ActualFlow/ShortScaled.lean) proves the coefficient bound and homogeneity of the two cubic expressions. [ShortExtraction](../../LengthGrowth/ActualFlow/ShortExtraction.lean) and [ShortCost](../../LengthGrowth/ActualFlow/ShortCost.lean) turn the two integer estimates into pointwise bounds for the state and both response columns throughout each interval. Cauchy–Schwarz introduces factors of 169 and 338 in the squared estimates.
4. [ShortChain](../../LengthGrowth/ActualFlow/ShortChain.lean) constructs the continuous trial. The [finite comparison](FiniteComparison.md) then supplies the exact family of solutions and its terminal error estimates. [ShortSigns](../../LengthGrowth/ActualFlow/ShortSigns.lean) applies the stable-tail theorem and proves the zero count. This discharges the trial hypothesis left in the earlier comparison note.
5. [ShortTailTransfer](../../LengthGrowth/ActualFlow/ShortTailTransfer.lean) gives the original decay bound starting at 112. [ShortFlux](../../LengthGrowth/ActualFlow/ShortFlux.lean) uses the explicit primitive from [RotatingBalance](../../LengthGrowth/ActualFlow/RotatingBalance.lean) to prove the two limits.

The [verification record](BalancedFrontVerification.json) lists the modules, import hashes and project audit. The project entry is [LengthGrowth.lean](../../LengthGrowth.lean).
