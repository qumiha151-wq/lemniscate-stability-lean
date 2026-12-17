# 闭曲线的自相似解可以怎样分类

[原文第 1.2 节](https://arxiv.org/html/2404.12619v3#S1.SS2) · [英文研究稿](Analytic.tex) · [Lean 总结论](../../SolitonClassification/ArcConclusion.lean) · [核验记录](verification.json)

**后续改进。** [交点与有限采样](../Contact/README.zh.md)把下文的曲率零点数降为二次上界，也给出了两张图形的显式四次交点上界。两项改进均已通过 Lean。归一化长度有上界时，任意足够多的不同采样点可以确定整张图形。

## 先分清要保留什么

同一条圆绕一圈或绕两圈，留下的图形相同，作为带参数的闭曲线却不同。镜像、逆向走一遍也需要区分。这里给出三种各自一一对应的参数分类。允许任意转数、零曲率点、自交、旋转和重复覆盖。

| 分类对象 | 视作相同的变化 | 唯一编号 |
|---|---|---|
| 有向闭浸入，保留绕行次数 | 平移、旋转、正比例缩放、改变起点 | 五个实数 |
| 有向曲线，不计绕行次数 | 再允许重复覆盖 | 四个实数 |
| 平面上的图形 | 再允许逆向和镜像 | 四个实数，使用下文的符号规则 |

每组允许的参数都能还原出闭浸入，以及一条在 $t\ge0$ 上光滑、满足纯法向方程的自由弹性流。甚至只要某条流在一列趋近于零的正时刻具有同一个非平凡紧集的保向相似像，初值就属于这里的分类。

**新的判据只用一个全局实解析函数和有限次比较。** 先前的[有理多项式判据](../Parameters/README.zh.md)与此处的五元组参数域完全相同。新的证明不需要搜索有理证书或数值积分。精确求解析函数的零点仍是实质性问题。这个结果给出了完整的参数对应，尚未逐族数清所有根，也没有给出用浮点数在有限步内判定精确相等的方法。

## 第一步，把运动化为一条定常方程

令 $X$ 按弧长参数化，$T=X'$，$N=JT$，$J$ 是正向直角旋转，$T'=kN$。求常数 $a,b$ 和向量 $c$ 使

$$
V=aX+bJX+c=UT+WN,\qquad W=-k''-\frac12k^3 .
$$

这与能作自相似演化等价，且自动有 $a>0$。以 $o=-(aI+bJ)^{-1}c$ 为中心，尺度和转角分别为 $(1+4at)^{1/4}$ 和 $(b/a)\log((1+4at)^{1/4})$。沿曲线重新标记点可以精确消掉切向速度。

取 $d=a^{1/4}$。按字典序把 $(k,U,W)$ 最大的点选作起点，先比 $k$，并列再比 $U$，仍并列才比 $W$。把起点移到原点、切向量转到向右，放大 $d$ 倍并重新使用弧长。圆的旋转可以省去，统一取 $b=0$。五个数是

$$
\left(dL,\ b/a,\ k(0)/d,\ U(0)/d^3,\ W(0)/d^3\right).
$$

即使最大值出现多次，初值唯一性也保证归一化后的整条轨道逐点相同。

## 第二步，用一次返回选出允许的五元组

下面的字母均指归一化后的量。给定 $p=(L,b,K,u,w)$，取 $X(0)=0$、$T(0)=(1,0)$、$k(0)=K$、$v(0)=0$，令

$$
X'=T,\quad T'=kJT,\quad k'=v,\quad
v'=-\langle X+bJX+(u,w),JT\rangle-\tfrac12 k^3 .
$$

记 $Z=(X,T,k,v)$，并令 $U,W$ 为 $X+bJX+(u,w)$ 的切向、法向分量。

1. 要求 $L>0$ 和 $\mathcal R(p)=\sum_{\nu=1}^6(Z_\nu(L)-Z_\nu(0))^2=0$。这个返回条件同时检查位置、切向和曲率数据。只看曲率重复会漏掉闭合条件。
2. 若 $w=-K^3/2$、$b=Ku$、$K^4=2$ 同时成立，就是圆，只保留 $b=0$。比较表只含起点。
3. 否则取 $[0,L]$ 上全部 $v=0$ 的点作比较表。在每一点比较 $(k,U,W)$，要求都不超过 $(K,u,w)$。

方程在任意初值、系数及正负弧长上都有唯一解，并且联合实解析。关键是 $|T|$ 不变，而 $\sqrt{1+v^2+k^4/4}$ 的导数绝对值至多为 $|W|$。有限弧长下位置和 $W$ 都有界，因而不发生有限弧长爆破。局部解析性来自连续路径空间上一个导数为恒等映射的解析逆函数问题。

**为什么比较表一定有限。** 归一化长度不超过 $M$ 时，设

$$
S=(1+16M^2)M,\quad E=1+48M^2+S,\quad
C=576E^3+2ES+3E^2,\quad A=1+M+2E+4C .
$$

非圆情形中，$k$ 和 $v$ 各自的零点数至多为 $3(\lfloor4AM\rfloor+1)$。要点是它们都满足

$$
|y^{(4)}|\le12A^4|y|+12A^3|y'|+3A^2|y''| .
$$

如果长至多 $1/(4A)$ 的区间含有四个不同的零点，连续用罗尔定理得到各阶导数直到三阶的零点。再从这些零点积分，四阶导数的最大绝对值至多为自身的 $27/64$，只能为零。由相同估计推广到整条曲线。这条引理本身只需四阶连续可微。

## 第三步，删除绕行次数和方向信息

删去 $L$ 后得到 $q=(b,K,u,w)$。这个四元组固定了整条轨道。它有唯一最短正周期，所有允许的 $L$ 恰好是这个周期的正整数倍。位置函数本身的周期也完全相同。

如果只看图形，对平面方向 $\eta=\pm1$、行进方向 $\varepsilon=\pm1$ 的四种组合，各自在同一张比较表上求一次字典序最大值

$$
\big(\eta b,\ \eta\varepsilon k,\ \varepsilon U,\ \eta\varepsilon W\big).
$$

**四个最大值里按字典序最小的，就是图形唯一编号。** 四个候选允许重复。两张图形相似当且仅当编号相同。无需重新积分，也无需在平面上试旋转角度。

证明还给出两条独立的刚性结论。

* 任意两条实解析、正则、常速的闭曲线只要有无穷多个公共点，整条像集就重合，参数之间只差仿射变换。在最短周期内，同一曲线上对应同一位置的不同参数对只有有限多个。
* 对任意按弧长参数化的四阶连续可微闭浸入，只要它完全落在上述自相似图形里，就必须走完整张图形，且满足同一自相似方程。证明把图形用有限条可取局部反函数的弧覆盖。每个开区间里都有一段落在某条弧上，单位速度使局部换参只能平移或反向，连续性再把方程延拓到全部点。

## 核验范围

| 想核对的内容 | Lean 入口 |
|---|---|
| 流和无穷小方程的等价 | [MomentEquivalence](../../SolitonClassification/MomentEquivalence.lean) |
| 全局解析性和精确返回 | [ArcEvolution](../../SolitonClassification/ArcEvolution.lean) · [ArcReturn](../../SolitonClassification/ArcReturn.lean) |
| 零点数上界与两种参数域相同 | [ArcCriterion](../../SolitonClassification/ArcCriterion.lean) |
| 有向五元组、实际流、覆盖次数 | [ArcAnswer](../../SolitonClassification/ArcAnswer.lean) · [ArcQuad](../../SolitonClassification/ArcQuad.lean) · [ArcCovers](../../SolitonClassification/ArcCovers.lean) |
| 无穷交点与最短周期 | [ArcIntersection](../../SolitonClassification/ArcIntersection.lean) · [ArcPrimitive](../../SolitonClassification/ArcPrimitive.lean) |
| 四个符号组合和图形等价判别 | [ArcSigns](../../SolitonClassification/ArcSigns.lean) |
| 任意图形的充要条件和包含刚性 | [ArcInside](../../SolitonClassification/ArcInside.lean) · [ArcConclusion](../../SolitonClassification/ArcConclusion.lean) |
| 公理依赖 | [ArcAudit](../../SolitonClassification/ArcAudit.lean) · [记录](verification.json) |

本次在 Lean 4.33.1 上使用同版本预编译依赖和 `--setup`。核对 61 个模块的源码和对象文件、直接项目依赖的哈希，编译分类项目总入口和公理审计。新增命名空间 `ClosedSimilarity.ShapeMoments.Shooting` 的 528 项声明只依赖 `propext`、`Classical.choice`、`Quot.sound`。没有使用原生计算判定。可在本项目根目录执行

```text
lake build SolitonClassification.ArcAudit
lake build SolitonClassification.AxiomAudit
```

英文稿第 9 节另用[受限解析函数的 o-极小性与胞腔分解](https://webusers.imj-prg.fr/~antoine.chambert-loir/enseignement/2025-26/omin/omin.pdf)推出，在每个归一化长度有上界的范围，参数域只有有限多个连通分支，两张不同图形的交点数也有统一上界。**这部分是书面推论，未纳入 Lean 核验，连通分支有限也不意味着形状只有有限多个。** 第 9 节的算例和第 2 节对时间序列中镜像的扩展也按书面推导给出。静态图形允许镜像的结论已通过 Lean。

[Miura 与 Wheeler 原论文](https://doi.org/10.1016/j.jfa.2025.111030)发表于 2025 年。[Andrews 与 Wheeler 的预印本](https://arxiv.org/abs/2601.21227)构造了无穷多种纯膨胀解。这里的参数域也允许旋转。
