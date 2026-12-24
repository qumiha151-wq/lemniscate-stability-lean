# 中心拐点决定最短周期

[回返定理](../../SolitonClassification/Spiral/RotatingReturn.lean) · [分步证明](../RotatingFamily/README.zh.md) · [英文研究稿第 5 节](../HighStress/RotatingRadialWave.md)

## 为什么允许旋转

记切向和法向支撑分别为 $q=X\cdot T$ 和 $p=X\cdot N$，取弧长参数。相似解满足

$$
 k'=v,\qquad v'=-k^3/2-ap-bq,\qquad p'=-kq,\qquad q'=1+kp .
$$

在 $k=p=q=0$ 的位置 $t$，把参数换成 $2t-s$，同时将 $k,p,q$ 取反并保留 $v$。新旧解满足相同方程和同一初值，因而完全相同，旋转系数 $b$ 保持不变。这里的中心拐点条件只要求中心位置和零曲率，允许曲率零点退化。

[`Pin.symmetry` 与 `Pin.even_angle`](../../SolitonClassification/Spiral/CentralSection.lean) 由此证明切向角关于 $t$ 为偶函数，位置为奇函数。若 $0$ 和 $t>0$ 都满足条件，则 $2t$ 是位置周期，曲率在这个周期上的积分等于零。`Half.curve` 和 `Half.law` 直接构造闭合单位速曲线并验证位置形式的相似方程。

## 这个判据也是必要的

[`Pin.period_iff`](../../SolitonClassification/Spiral/LeastReturn.lean) 证明，在起点为中心拐点时，

$$
      X(s+2t)=X(s)\ \text{对所有 }s\text{ 成立}
       \quad\Longleftrightarrow\quad k(t)=p(t)=q(t)=0.
$$

从左向右，周期使两次求导后的曲率也有相同周期。在 $-t$ 和 $t$ 比较位置及曲率，奇性便给出所需的三个零值。由于 $q'(0)=1$，第一个正的回返时间与零隔开。回返时刻组成闭集，因此只要存在正回返，就存在最早的一个。对应位置周期恰为它的两倍。无需预先假定两个切向量不同，也不需要排除其他位置的自交。

## 旋转解与镜像只有有限个公共点

[`overlap_rates` 和 `reflected_finite`](../../SolitonClassification/Spiral/RotatingReturn.lean) 对所有非常曲率的归一化闭合相似解成立。若把第一条曲线放大 $r>0$ 倍并作刚体运动后，与第二条曲线有无穷多个公共点，则

$$
  a_2 r^4 = a_1,\qquad b_2 r^4=\varepsilon b_1 ,
$$

其中保持平面定向时 $\varepsilon=1$，反转时为 $-1$。证明用解析弧延拓恢复弧长参数，再比较两个相似运动的系数。取两条曲线相同且 $b_1\ne0$，就排除了任何反向相似变换下的无限交集，包括仅作为点集的镜面对称。

`primitive_from_return` 将上述结论应用于实际支撑方程。它需要给定一个正回返，不能单独证明这样的解一定存在。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Spiral.RotatingReturnAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1450 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Spiral/RotatingReturnAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Spiral` 中 91 个声明，其中 72 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
