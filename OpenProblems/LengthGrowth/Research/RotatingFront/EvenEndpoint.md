# 两种端点条件共用一个时间权重

[主定理 matched_solvers](../../LengthGrowth/ActualFlow/EdgePair.lean) 同时提供[闭曲线研究稿](LogarithmicClosedFlow.md)第 4 节使用的两个固定半轴求解器。左端保留实际剖面的非局部线性化，右端只含常系数算子。两边使用同一个任意小的正指数权重。证明不依赖空间频率网格。

## 一个平方恒等式

取 $H=L^2(0,\infty;\mathbb C)$，内积对第二个变量线性。令

$$
 A_0 u=-u^{(4)}-\tfrac52 u''-2u .
$$

在每个端点，以下两种条件中任意一组都使边界乘积消失。

* 奇反射条件为 $u(0)=u''(0)=0$。
* 偶反射条件为 $u'(0)=u'''(0)=0$。

对同一类条件的两个函数有 $\langle u'',v''\rangle=\langle u,v^{(4)}\rangle$。因此

$$
 \langle u,(z-A_0)u\rangle
  =(z+7/16)\|u\|_2^2+\|u''+(5/4)u\|_2^2.
$$

这一公式同时给出单射性和一致估计。在 $\operatorname{Re} z\ge-1/4$ 上，四阶方程给出最高阶导数的界，分部积分控制中间阶导数，得到

$$
 \max_{0\le j\le4}\|u^{(j)}\|_2\le 60\,\|(z-A_0)u\|_2 .
$$

详见 [EdgeCoercive](../../LengthGrowth/ActualFlow/EdgeCoercive.lean) 和 [EdgeDomain](../../LengthGrowth/ActualFlow/EdgeDomain.lean)。常数 60 对应五个分量取最大值的范数。

## 两个指数函数足以改变边界条件

先取已知的奇反射解 $d$。特征方程 $b^4+(5/2)b^2+2+z=0$ 有两个实部为正且平方不同的根 $b,c$。令

$$
 u(x)=d(x)+\alpha e^{-bx}+\beta e^{-cx}.
$$

附加项满足齐次方程。一阶、三阶迹的改变量由系数矩阵

$$
 \begin{pmatrix}-b&-c\\-b^3&-c^3\end{pmatrix}
$$

给出，行列式为 $bc(c^2-b^2)\ne0$。因此这两个迹可以任意指定。特别地可以同时指定为零。这里仅需逐点求解这个二阶线性系统。一致界来自上面的平方恒等式，无须统一估计根的分支或系数。

[EdgeLift](../../LengthGrowth/ActualFlow/EdgeLift.lean) 证明任意迹的存在性。[EdgeInverse](../../LengthGrowth/ActualFlow/EdgeInverse.lean) 证明偶反射问题有双边逆，并用预解恒等式给出连续性，界为 $\|S(z)-S(w)\|\le 3600|z-w|$。

## 时间方程

[EdgeEvolution](../../LengthGrowth/ActualFlow/EdgeEvolution.lean) 将时间 Plancherel 论证推广到闭的空间导数图像。左端用[已有的竖线选择定理](ResolventLines.md)。右端在 $z=-\eta+2\pi i\xi$ 上只要求 $\eta\le1/4$。左端选出的 $0<\eta<1/8$ 自动适用于右端。

对正时间的实数据 $g=e^{\eta t}f$，把 $g$ 零延拓成 $\tilde g$。两个有界实线性算子给出全时间轴上的 $p$ 和 $q$，分别表示 $e^{\eta t}u$ 的空间导数（零至四阶）和 $e^{\eta t}u_t$。记 $Jp$ 为第零分量，$A$ 为相应的线性化。则

$$
 q=\tilde g+Ap,\qquad (Jp)'=q+\eta Jp
$$

在全时间轴上成立，第二式按分布理解。对每个实数据，空间导数各分量几乎处处为实。[EdgeReal](../../LengthGrowth/ActualFlow/EdgeReal.lean) 和 [EdgeResponse](../../LengthGrowth/ActualFlow/EdgeResponse.lean) 处理实部投影。[EdgeUnweight](../../LengthGrowth/ActualFlow/EdgeUnweight.lean) 去掉权重，并证明正时间上的加权范数估计。

## 适用范围

这里将正时间的**外力**延拓为零。左端没有强加零初值。右端的零初值需要另证。向移动区间拼接时还须控制截断误差和非线性项。这里的结论仅涉及固定半轴上的线性问题。

[本次 Lean 审计记录](EvenEndpointVerification.json)
