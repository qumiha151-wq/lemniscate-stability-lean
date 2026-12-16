# 哪些闭曲线会自相似地演化

研究稿及 Lean 4 核验记录，2026 年 12 月。英文证明见 [Parameters.tex](Parameters.tex)。[原问题](https://arxiv.org/html/2404.12619v3#S1.SS2)要求去掉曲率条件。

## 结论怎样读

在平面有向闭浸入中，允许自交、零转数、多重覆盖和旋转。按弧长参数写曲线，把平移、旋转、正比例缩放和起点变化视为相同。保留行进方向和覆盖次数。给定一条这样的曲线，以下三个条件等价。

1. 它是一条光滑自相似自由弹性流的初值。流在整个 $t\ge0$ 上满足纯法向方程，包含初始时刻的右导数。
2. 存在一条这样的自由流，在一列趋于零的正时刻，其像集都是某个固定非平凡紧集的保向相似像。无需给出不同时刻的点怎样对应。
3. 设 $T$ 为单位切向量，$N=JT$ 为向左旋转直角后的法向量，$k$ 为有符号曲率。存在实数 $a,b$ 和常向量 $c$ 使

$$
\langle aX+bJX+c,N\rangle=-k_{ss}-\tfrac12k^3.
$$

只要上式成立，必有 $a>0$。取 $o=-(aI+bJ)^{-1}c$，相似演化可绕 $o$ 放大 $\rho=(1+4at)^{1/4}$ 倍，同时转过 $(b/a)\log\rho$。沿曲线重新标记点，恰好消去切向分量。

每个这样的相似类唯一对应下文参数域中的一组五个数。反过来域内的每一组数都能还原出一条满足上述方程的曲线和一条光滑的纯法向流。

**这里给出的是参数分类。** 参数域由可数个有理代数条件刻画。它回答什么数据对应且只对应一种形状，也能逐次逼近整条曲线。哪些数据落在同一连续族中、每组转数和拐点数对应几种形状、是否全部孤立，仍是更细的几何问题。证明不要求自相似性已经由某个可微的变换族给出，也没有断言任意两条同初值的时间路径都相等。

## 五个数从哪里来

令 $V=aX+bJX+c=UT+WN$，$v=k_s$。由微分直接得到

$$
k_s=v,\qquad v_s=-W-k^3/2,\qquad U_s=a+kW,\qquad W_s=b-kU.
$$

$W$ 由曲率决定。相减再用周期性可见 $a$ 唯一，两个 $U$ 之差为常数，它与 $k$ 的乘积又是常数。故非圆情形下 $b,U$ 也唯一。圆的转动可以用重新标记消去，统一取 $b=U=0$。

先最大化 $k$，若有并列，再依次最大化 $U,W$。记取到的点为 $s_*$，记 $d=a^{1/4}$。把该点移到原点并使切向量向右，放大 $d$ 倍，重新使用弧长。此时 $a=1$，$v(0)=0$。记录

$$
\left(dL,\;\frac ba,\;\frac{k(s_*)}d,\;\frac{U(s_*)}{d^3},\;\frac{W(s_*)}{d^3}\right).
$$

归一化后，这五个量给出周期和多项式微分方程的全部初值、系数。即使还有多个并列点，由初值唯一性，它们给出的归一化曲线也逐点相同。以圆为例，令 $\kappa=\pm 2^{1/4}$，符号由方向决定。绕 $m$ 圈对应的五个量是 $(2\pi m/|\kappa|,0,\kappa,0,-\kappa^3/2)$。

## 两处解析简化

**只看像集就足够。** 用模板上的两个点把相似变换取子列归一化，使其趋于恒等变换。把时间、线性部分与恒等的差、平移这三者同时除以它们组成的向量的范数。极限给出一条无穷小相似运动。遇到自交时，两条切线不平行的参数对在重合点集中是孤立的，所以这样的参数至多可数。在其余稠密的参数处，用弦的极限取行列式就消去了重新标记的影响。最后用连续性延拓到每一点。如果归一化后的时间分量为零，则有非零的相似向量场处处相切，周期性迫使曲率恒定。

**只用长度控制全部系数。** 令 $S=k^2T/2+vN$。两个恒等式

$$
(S\cdot X)'=k^2/2-W(X\cdot N),\qquad (S\cdot V-bk)'=ak^2/2-W^2
$$

先推出 $a>0$。在 $a=1$、$L\le M$、$X(0)=0$ 时，将前式乘四减去后式的两倍，所得导数至少为 $k^2+W^2-16M^2$。把它与 $(v^2+k^4/4)'=-2vW$ 配合，就能先控制 $k,v$。再用 $v''=kU-b-3k^2v/2$ 在两种不同曲率处作比较，控制 $U,b$。英文稿第 4 节给出同一个有理多项式上界 $R(M)$。不需在参数空间中试射寻找边界。

## 参数域如何定义

英文稿第 5–6 节和 [MomentSingle.lean](../../SolitonClassification/MomentSingle.lean) 给出精确判据。任取正有理数 $M$，使它不小于候选五元组的第一项。使用同一个 $R(M)$。

1. 用有理弧长比例处的位置、切向量、曲率、曲率导数作为多项式符号。列出周期、单位切向量、初值、一阶差和二阶余项的有理不等式。另加用于选取最大值及处理圆的条件。正反两边的二阶余项界保证每个可行赋值都延拓为真正的微分方程解。
2. 设 $p$ 为五个观测多项式。若能由有限多个条件证明 $\sum_i(p_i-q_i)^2-r\ge0$，便排除以有理点 $q$ 为中心、半径平方为有理数 $r>0$ 的开球。证明只使用有理恒等式、平方、加法、非负有理倍和乘以 $R\pm x_i$。紧性和正泛函分解保证在固定附加条件下，每个不可行点都被某个这样的球排除。
3. 并列点的比较按精度逐次要求。不同测试不能各自挑选不同曲线逃避比较，因为同一组观测值至多对应一个初值解。最终只需要对五个数进行比较，定义里不量化未知曲线。
4. 对已知可行的五元组，反驳一个相反的不等式就能证明任一采样值的严格上下界。将一周等分为 $n$ 段，每个坐标的表格误差小于 $\eta$，则全周误差小于 $R(M)/n+\eta$。没有给出证书搜索的统一耗时上界。

## Lean 入口

所有下列文件属于同一个独立项目，命名空间为 `ClosedSimilarity.ShapeMoments`。

| 要检查的内容 | 入口 |
|---|---|
| 纯法向方程、图像回归和静态方程等价 | [MomentPhysical](../../SolitonClassification/MomentPhysical.lean) · [MomentEquivalence](../../SolitonClassification/MomentEquivalence.lean) |
| 自交点和无需光滑配对的必要性 | [MomentTransverse](../../SolitonClassification/MomentTransverse.lean) · [MomentNecessary](../../SolitonClassification/MomentNecessary.lean) |
| 实际构造光滑的全时流 | [MomentGlobal](../../SolitonClassification/MomentGlobal.lean) |
| 一一对应及相似类 | [MomentRational](../../SolitonClassification/MomentRational.lean) |
| 应力、转速和所有样本的统一界 | [MomentStress](../../SolitonClassification/MomentStress.lean) · [MomentPitch](../../SolitonClassification/MomentPitch.lean) · [MomentCeiling](../../SolitonClassification/MomentCeiling.lean) |
| 多项式证书的完备性 | [MomentPositive](../../SolitonClassification/MomentPositive.lean) · [MomentExclude](../../SolitonClassification/MomentExclude.lean) |
| 五元组总定理、每组参数均实现、全周逼近 | [MomentAnswer](../../SolitonClassification/MomentAnswer.lean) |
| 公理审计 | [MomentAudit](../../SolitonClassification/MomentAudit.lean) · [本次核验记录](verification.json) |

在本项目根目录运行下列命令。版本由 [lean-toolchain](../../lean-toolchain) 固定。

```text
lake build SolitonClassification.MomentAudit
lake build SolitonClassification.AxiomAudit
```

本次本地核验使用 Lean 4.33.1、项目相同版本的已编译依赖及 `--setup`。逐项核对 88 个模块的源文件、对象文件及项目直接依赖的哈希后，编译总入口和项目公理审计。新增命名空间中检查了 1,331 个声明。总定理的公理依赖仅为 `propext`、`Classical.choice`、`Quot.sound`。没有使用原生判定或接入数值轨道。记录中的对象文件哈希用于追溯本次核验，其他机器不要求产生字节相同的编译产物。

## 相关工作

[Miura 与 Wheeler 的原文](https://doi.org/10.1016/j.jfa.2025.111030)发表于 2025 年。[Andrews 与 Wheeler 的预印本](https://arxiv.org/abs/2601.21227)给出了无穷多个几何上不同的纯膨胀例子。本参数分类也允许旋转，不依靠预先给出的例子清单。
