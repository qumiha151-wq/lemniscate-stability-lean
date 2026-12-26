# 最优长度系数与两种旋转方向

[`optimal_lower`、`optimal_rotations`、`sharp_even`](../../SolitonClassification/Excess/SharpLength.lean) · [归一化](../../SolitonClassification/Excess/UnitComparison.lean) · [证明索引](../LengthExcess/README.zh.md)

记 $A^2$ 为最大应力、$L$ 为闭合周期的弧长。令

$$
 Q=\frac{(L-\Lambda_*A) A^{1/3}}{\log A},
 \qquad c=\frac{2c_*^2}{3\omega}.
$$

**最优性。** 对任意 $\beta<c$，所有充分大的 $A$ 都满足 $Q>\beta$。Lean 将所有满足此性质的下极限常数收集为 `lowerConstants`，证明其最大元恰为 $c>0$。

**实现。** 给定任意精度 $\varepsilon>0$ 和任意幅度门槛 $R$，每个充分大的偶数 $n$ 都有一对互为镜像的单位生成元旋转解。两者的最短周期内都恰有 $n$ 个简单拐点，旋转系数的符号相反，转数为零，并且

$$
 A>R,\qquad |Q-c|<\varepsilon .
$$

同一序列还具有[旋转膨胀解主定理](../RotatingExpanders/README.zh.md)中的全时纯法向演化、交角极限、不同拐点数的图像分离和密度极限。若旋转系数的符号为 $\sigma$，则 $\pi b A^{2/3}/4\to-\sigma c_*$，最大应力点的横向偏移乘 $A^{2/3}$ 趋于零。

## 为什么重新归一化不影响系数

[径向估计](../RadialEstimate/README.zh.md)先在膨胀系数为 1 时完成。改成单位生成元时，缩放量 $t$ 满足 $t^8=(1+b^2)^{-1}$。因此 $A$ 变为 $tA$，$L/A$ 的相对变化至多为 $b^2=O(A^{-4/3})$，小于对数项的量级。两个归一化下的 $A^{-4/3}\log A$ 之比趋于 1。上述证明不假设同一拐点数的解唯一。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Excess.SharpLengthAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1570 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Excess/SharpLengthAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Excess` 中 1274 个声明，其中 955 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
