# 两个矩条件完全刻画周期方程的可解性

给定连续的 $2\pi$ 周期函数 $f$，考虑[平稳波](../StationaryWave/README.zh.md)上的 $Jv=f$。记 $T=(T_x,T_y)$，$N=(-T_y,T_x)$，括号表示周期平均。

[`periodic_range`](../../Migration/Carrier/PeriodicRange.lean) 和 [`cell_inverse`](../../Migration/Carrier/CellInverse.lean) 证明

$$
 \langle fN\rangle=0
 \quad\Longleftrightarrow\quad
 \text{有周期解}
 \quad\Longleftrightarrow\quad
 \text{有唯一满足 }\langle vN\rangle=0\text{ 的周期解}.
$$

解是经典的 $C^4$ 函数。若 $f\in C^m$，则 $v\in C^{m+4}$，光滑输入给出[光滑解](../../Migration/Carrier/CellRegularity.lean)。这里的正则性针对周期变量。

## 构造逆算子

设应力常数为 $C$，一周期水平位移为 $d>0$。从[一阶表示](../JacobiModes/README.zh.md)得到

$$
 a'=\frac{T_y f}{2C},\qquad b'=\frac{T_x f}{C},\qquad
 (x,y)'=\left(a+\frac{kf}{2C^2}\right)T+bN.
$$

周期解及其导数决定周期的 $a,b$，积分即得[两个必要条件](../../Migration/Carrier/StressMoments.lean)。反过来，先令四个初值为零，[逐次积分](../../Migration/Carrier/ForcedFrame.lean)。这时 $a,b$ 已经周期，$(x,y)$ 每周期多出固定位移 $(u,w)$。把平稳波记为 $\gamma=(X,Y)$，对位移场作[一次修正](../../Migration/Carrier/CloseFrame.lean)

$$
 (x,y)\longmapsto (x,y)-\frac{u}{d}\gamma-\frac{w}{d}(-Y,X).
$$

取修正后的法向分量就得到周期解。再加任意平移的法向分量，即得全部周期解。

## 消除平移自由度

恒等式 $(kk')'=C^2-3k^4/4$ 和 $(k^3)'=3k^2k'$ 给出[精确的平均矩阵](../../Migration/Carrier/CellMass.lean)

$$
 M=\langle N\otimes N\rangle=\begin{pmatrix}2/3&0\\0&1/3\end{pmatrix}.
$$

从任一解里减掉 $N\cdot M^{-1}\langle Nv\rangle$，得到[唯一的正交代表](../../Migration/Carrier/MassProjection.lean)。这一步只涉及两个实数。

## 接续证明

[雅可比算子的定量谱隙](../BlochGap/README.zh.md)用二阶差分得到复乘子的统一估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.PeriodicInverseAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 31 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/PeriodicInverseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier` 中 430 个声明，其中 345 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
