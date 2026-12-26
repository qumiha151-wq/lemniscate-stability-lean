# 有效方程的能量与长度

[原稿](../LongChords/PhaseCoordinates.md) · [长度公式](../LongChords/LengthRecovery.md) · [时间链式法则](../PhaseTimeTrace/README.zh.md) · [Lean 主证明](../../LengthGrowth/LongChords/PhaseBalance.lean)

## 定理的输入和结论

固定一个内部紧时间区间。写 $X_a=u^{-2}\xi$，$|\xi|=1$，$P$ 为相位周期。`Time.Motion` 的两个分量满足弱方程
$$
 X_t=-3b\,u^4(u^2\xi)_a,\qquad b>0.
$$
空间迹绝对连续且周期。在同一个满测时间集上，方程对每个空间平方可积测试函数成立。时间控制用可积函数 $d\ge1$ 表示，每个坐标的位移满足
$$
 \|X(t)-X(s)\|_2^2\le |t-s|\left|\int_s^t d\right|.
$$
`Time.Admissible` 要求 $K\ge u^4$，且 $\xi$ 与 $(u^4-K)\xi$ 各分量的空间导数平方积分不超过 $d$。这样把所用的平方可积条件明确列为假设。

[`Time.Motion.balance`](../../LengthGrowth/LongChords/PhaseBalance.lean) 给出绝对连续代表
$$
 M=\int u^2,\qquad \ell=b^{-1}\int u^{-2},\qquad
 M'=-3b\int(8u^8u_a^2+u^{10}|\xi_a|^2),\qquad
 \ell'=3\int u^6|\xi_a|^2.
$$
代表在正则时刻和空间积分一致，导数公式几乎处处成立。$M$ 严格递减，$\ell$ 严格递增。若在每个正初时刻开始的子区间上都有同一个能量代表，则 `Time.fourth_root` 给出
$$
 M(t)\le (25/(96b))^{1/4}P^{3/2}t^{-1/4}.
$$

## 直接使用下支撑

取 $F=cM+d_0 b\ell$，系数分别选 $(0,1)$ 和 $(1,K)$。在一个正则时刻固定 $u,\xi$，对另一切片 $v,\eta$，点态下支撑的余项恰好等于
$$
 \frac{c(v^2-u^2)^2+(d_0-cu^4)(1-\xi\cdot\eta)}{v^2}\ge0 .
$$
[`Slice.remainder`、`Slice.support`、`Slice.rate_pair`](../../LengthGrowth/LongChords/PhaseSupports.lean) 给出余项、积分不等式和速度配对。分部积分把切线的变化改写成位置变化与一个固定空间测试函数的配对。应用时间链式法则，再将两个结果相减，即可得到能量恒等式。`Time.inverse_bound` 在正能量子区间直接积分 $M^{-4}$ 的导数。

这些结论的起点是有效方程。原曲线序列的紧性、极限方程的推导与原长度的恢复属于另外的步骤。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.PhaseBalanceAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 173 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/PhaseBalanceAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 192 个声明，其中 124 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
