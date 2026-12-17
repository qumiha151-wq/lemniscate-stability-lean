# 由一阶和三阶导数控制漂移

[自由流的迁移问题](../Native/README.zh.md) · [解析证明](../Migration/Rolling/Estimates.lean) · [单个时间区间的迁移定理](../Migration/Rolling/Boundaries.lean)

把闭曲线的切向角记为 $\theta$，空间周期为 $L$。下文所有范数都是空间上的一致范数，时间固定。记

$$
f=\theta',\qquad g=f',\qquad D=P-\tfrac54 B'.
$$

这里 $B$ 近似 $f^2$，$P$ 是零均值的周期函数，$D$ 出现在角方程的输运项中。直接从近似解的系数重新估计 $g,B',P$，要多做三项大规模计算。下面的估计只用已有的两个导数上界和残差。

## 一个局部引理

设 $K>0$，$\|f\|_\infty\le K$ 且 $\|f''\|_\infty\le K^3$。在 $[x-1/K,x+1/K]$ 上应用均值定理，得到一点 $y$ 满足

$$
|g(y)|\le\frac{2K}{2/K}=K^2,\qquad
|g(x)-g(y)|\le K^3|x-y|\le K^2.
$$

所以 $\|g\|_\infty\le2K^2$。这里可以使用整条实线上的任意二次可微函数。周期延拓使得端点与内点完全相同。Lean 引理名为 `local_interpolation`。

## 应力常数可以消去

设有一个与空间无关的数 $M$，并且

$$
\|f^2-B\|_\infty\le K^2,\qquad
\|2fg-B'\|_\infty\le K^3,\qquad
\|g^2-B^2/2-M-P'\|_\infty\le K^4 .
$$

前两项给出 $\|B\|_\infty\le2K^2$ 和 $\|B'\|_\infty\le5K^3$。特别地，$g^2-B^2/2$ 处于 $[-2K^4,4K^4]$，故

$$
-3K^4\le M+P'(x)\le5K^4 .
$$

$P(0)=P(L)$ 保证存在 $y$ 使 $P'(y)=0$。把同一区间内 $x,y$ 两点的值相减，就有 $\|P'\|_\infty\le8K^4$。这一步完全消去了 $M$。再把 $x$ 移到一个周期内，用零均值写成

$$
P(x)=L^{-1}\int_0^L\left(P(x)-P(y)\right)\,dy.
$$

于是 $\|P\|_\infty\le8LK^4$，最终得到

$$
\boxed{\ \|D\|_\infty \le 8LK^4+\tfrac{25}{4}K^3.\ }
$$

周期性控制导数，零均值固定原函数的加法常数。这两个假设各有用途。证明不涉及傅里叶系数、截断阶数或浮点精度，也没有用到曲线的转数和嵌入性。对应的 Lean 引理为 `stress_size`、`primitive_size`、`drift_size` 和 `pointwise`。

## 如何用于闭曲线迁移

取 $L=2\pi<8$ 和 $K=160$。所需的三个上界随即成立，

$$
|f|\le160<512,\qquad |g|\le51200<2^{20},\qquad
|D|\le 41968640000<2^{36}.
$$

角方程中用到的两个导数恰是第一、第三阶。已经验证的端点平方因子及内部余项，同时约束零修正与实际闭合修正。将上面的估计用于零修正角函数，即可控制加入闭合修正后的误差。见 `correct` 和 `Barriers.spec`。原来的额外三项检查只对物理时间的第一段有用，对应数据文件 `P000`，网格编号为 `453`。

## 数学证明与整数运算的分工

每段在后续拼接时只提供边界、各时间系数对应的少量标量和一个存在性定理。中间的高阶多项式留在证明内部。选择 $b=2^w$，把有符号系数列 $a_j$ 看成一个整数 $\sum a_j b^j$。整数乘法计算卷积，逆序后再相乘的中间系数给出内积，模 $b-1$ 给出系数和的同余类。每次由同余类取回数值时，都要先证明范围足以排除混淆与进位。

空间求导的关键是给第 $j$ 个系数乘上 $j$。按 $j$ 的二进制位分别选出相应位置，再乘以该位的权重相加。因此数组处理只需对数层的移位和掩码操作。每层操作的位数随数据量增长。这个层数不代表总的位复杂度。

| 内容 | Lean 文件 |
| --- | --- |
| 掩码、逆序、有符号系数和卷积 | [Arrays](../Migration/Rolling/Arrays.lean) · [Values](../Migration/Rolling/Values.lean) |
| 与原三角多项式表示的等价性 | [Lanes](../Migration/Rolling/Lanes.lean) · [Paths](../Migration/Rolling/Paths.lean) · [Bridge](../Migration/Rolling/Bridge.lean) |
| 从整数等式推出残差、能量与漂移界 | [Estimates](../Migration/Rolling/Estimates.lean) |
| 从残差与端点条件推出单段几何结论 | [Boundaries](../Migration/Rolling/Boundaries.lean) |
| 产生候选数值和相应的证明项 | [Reader](../Migration/Rolling/Reader.lean) · [Producer](../Migration/Rolling/Producer.lean) · [Large](../Migration/Rolling/Large.lean) |

`Replay.certify` 为等式 $e=v$ 提交 $v=v$ 的自反性证明。内核必须确认两边按定义相等，才能接受该证明。元程序可以用快速求值猜测 $v$。最终依赖清单还会逐条检查，拒绝新公理及原生判定依赖。通用单段定理 `Migration.Rolling.Numeric.Description.edge` 的公理清单为 `propext`、`Classical.choice`、`Quot.sound`。应用该定理时，需要逐段证明数值前提、拼接所有区间并核对两端。

通用模块的独立编译记录见 [Methods.json](Methods.json)。在 `OpenProblems/Migration` 中可用 `lake build Migration.Rolling.Boundaries Migration.Rolling.Producer Migration.Rolling.Large` 复核这些模块。它们不包含任何特定角函数的 454 段数值结论。
