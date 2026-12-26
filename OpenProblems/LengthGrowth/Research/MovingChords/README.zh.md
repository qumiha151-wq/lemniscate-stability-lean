# 移动半径的时间积分界

[长度恢复原稿](../LongChords/LengthRecovery.md) · [空间估计](../ChordWork/README.zh.md) · [区间比较原理](../../LengthGrowth/ActualFlow/MovingAverage.lean)

## 时间求导

[`Evolution.Family.hasDerivAt`](../../LengthGrowth/LongChords/SweptAverage.lean) 处理随时间变化的标量坐标 $X$。写 $G(t,x)=\int_0^x X(t,y)\,dy$，则二次区间平均是
$$
 P_h(x)=\frac{G(t,x+2h)-2G(t,x+h)+G(t,x)}{h^2}.
$$
通过移动端点的求导公式，$hh'=1/2$ 时有
$$
 \frac{dP_h}{dt}=\partial_y A_h^2 X_t+
 \frac{Y(x+h)-P_h(x)}{h^2},\qquad Y(x)=\frac{X(t,x+h)-X(t,x)}h.
$$
求导与整周期积分交换后，`work_frame` 识别出上一节估计的被积函数。

## 起始误差和累计误差

[`Evolution.Slab.advance`、`Slab.initial`](../../LengthGrowth/LongChords/MovingChords.lean) 的假设是原稿中的有限频率分解及相应的局部界，还有 $E'=-D$ 和 $\epsilon^2D'\le CD$。这里 $C\ge1$ 可同时放大所有常数，切片的平方代价上界取 $C(D+\epsilon^2)$。写 $J_h=\int P_h^2$，对 $L\ge1$ 和 $h(t)^2=L^2\epsilon^2+t-s\le1$，
$$
 |J_{h(t)}(t)-J_{L\epsilon}(s)|\le800 C^3\big(E(s)-E(t)+L^{-2}\big),
$$
$$
 \left|J_{L\epsilon}(s)-\int V(s)^2\right|^2
 \le288 C^4 L^2(\epsilon^2D(s)+\epsilon^4)+72 C^4/L^2.
$$
观察的是平方范数，分坐标相加即可。`Evolution.Sequence.Regime.last` 证明若能量一致趋于连续函数、$\epsilon_j\to0$，则对任意趋于内部时刻的 $t_j$，有 $\epsilon_j^2D_j(t_j)\to0$。证明不假定 $D_j(t_j)$ 一致有界。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.MovingChordsAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 183 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/MovingChordsAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 645 个声明，其中 445 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
