# 拐点给出的能量尺度与最佳系数

[无应力下界的拐点计数与精确范围](AllMoments.zh.md) · [局部定理](LocalEllipse.zh.md) · [全周期不变量](Envelope.zh.md) · [实际流的应力判据](../Length/Stress.zh.md) · [相位方程的刚性](../Length/PhaseRigidity.zh.md) · [系数的有理界](window.py)

## 1　结论与精确常数

沿用[全周期定理](Envelope.zh.md)的记号，考虑所有 $A\to\infty$、$\min |S|\ge\delta A^2$ 的闭合自相似浸入，$0<\delta<1$ 固定。写 $2M$ 为拐点数，$U=L\int k^2ds$。不限制转数、遍历次数或对称性。记
$$
  F(x)=\left\langle (1+\sqrt x\cos\theta)^{1/2}\right\rangle,\qquad
  G(x)=\left\langle (1+\sqrt x\cos\theta)^{3/2}\right\rangle,\qquad
  J(x)=F(x)G(x),
$$
其中平均取自 $\theta$ 的一个周期，$0\le x\le1$。$J$ 在 $(0,1)$ 上只有一个临界点 $x_*$，是严格最大值点。置
$$
     x_\delta=\left(\frac{1-\delta}{1+\delta}\right)^2,\qquad
     K_\delta=J(\min(x_*,x_\delta)).
$$

**定理。** 比值
$$
                              \frac{U}{16\pi M^2}                       \tag{1}
$$
的全部子列极限恰好组成 $[1,K_\delta]$。即使只取没有镜面、彼此作为点集孤立、具有普通返回根的原始解，极限集合也相同。下界和上界均有对任意周期一致的误差 $O_\delta(A^{-2})$。最大可能的系数 $K=J(x_*)$ 与达到它的局部椭圆轴比 $t_{\rm opt}$ 满足
$$
 \begin{split}
   1.0852001106446299&<K<1.0852001106446300,\\
   0.1367627831805034&<t_{\rm opt}
             =\sqrt{\frac{1-\sqrt{x_*}}{1+\sqrt{x_*}}}<0.1367627831805035 .
 \end{split}                                                          \tag{2}
$$
这两个数字分别来自同一个最大化问题。$t_{\rm opt}$ 与固定转数下的选定轴比 $t_*$ 是不同的量。

**端点的刚性。** 以慢时间 $\sigma$ 的归一化长度为概率。如果 (1) 趋于 $1$，则局部轴比按此概率趋于 $1$。如果趋于 $K_\delta$，局部轴比依概率趋于 $\max(t_{\rm opt},\sqrt\delta)$。这两个结论都不排除在占比趋零的一段内出现其他轴比。它们也适用于以实际弧长取样，因为两种概率有统一可比的密度。

## 2　为什么任意多圈只需一道积分不等式

取 $\mathcal E_0=1+\min w$，$w=|S|/A^2$。由[全周期定理](Envelope.zh.md)有
$$
 \mathcal E=w+|Z|^2=\mathcal E_0+O(\varepsilon),\qquad
 \frac{M P\varepsilon}{\Sigma}=\frac{\mathcal E_0}{2}+O(\varepsilon),
 \qquad \varepsilon=A^{-2}.
$$
记 $\langle\cdot\rangle_\sigma$ 为整个慢周期的平均，$Z=X/(A\sqrt c)$，$\Sigma$ 为该周期的慢时长。利用 $ds=A\sqrt w\,d\sigma$ 及 $k^2/2=A^2wu(\phi)$，
$$
  L=A\Sigma\langle\sqrt w\rangle_\sigma,\qquad
  \tfrac12\int k^2ds
      =A^3\Sigma\left(\gamma\langle w^{3/2}\rangle_\sigma
                           +O(\varepsilon)\right).                    \tag{3}
$$
第二式把相位函数 $u$ 换为其均值 $\gamma$，用 (3) 的快相位方程，即[全周期稿第 2 节](Envelope.zh.md)的方程，跨完整周期分部积分即可。

设
$$
          x(\sigma)=\left(\frac{1-t(\sigma)^2}{1+t(\sigma)^2}\right)^2
                   =1-4j(\sigma)^2/\mathcal E(\sigma)^2 .
$$
这个表达式在圆附近也光滑。对任意起点，在时长 $\pi/\omega$ 的区间上以 (4) 的谐振子代替真实慢变量，误差 $O(\varepsilon)$，且在谐振子上
$|\Pi|^2=(\mathcal E/2)(1+\sqrt x\cos(2\omega\sigma+\alpha))$。将起点本身再在全周期平均一次。由周期性，每个可积函数的滑动平均再平均等于原平均。因而
$$
 \begin{split}
   \langle \sqrt w\rangle_\sigma
       &=(\mathcal E_0/2)^{1/2}\langle F(x)\rangle_\sigma+O(\varepsilon),\\
   \langle w^{3/2}\rangle_\sigma
       &=(\mathcal E_0/2)^{3/2}\langle G(x)\rangle_\sigma+O(\varepsilon).
 \end{split}
$$
由 $\gamma P^2=8\pi$ 得
$$
          \frac U{16\pi M^2}=
             \langle F(x)\rangle_\sigma\langle G(x)\rangle_\sigma
                                   +O_\delta(A^{-2}).                  \tag{4}
$$
这里的振子常数也可直接求出。第一积分 $(U_0')^2+U_0^4/4=1$ 给出 $P=\sqrt2\,{\rm B}(1/4,1/2)$，$\gamma P=\sqrt2\,{\rm B}(3/4,1/2)$，两式相乘即得。式 (4) 右边是两个平均值之积，不能未经证明就把它换成 $J(x)$ 的平均值。

## 3　两个矩的精确优化

令 $x$ 为 $[0,x_\delta]$ 上任意随机变量，独立取均匀角 $\theta$，令 $W=1+\sqrt x\cos\theta$。由 Cauchy 不等式，
$$
       \mathbb E F(x)\,\mathbb E G(x)
         =\mathbb E\sqrt W\,\mathbb E W^{3/2}
         \ge(\mathbb EW)^2=1 .
$$
由于 $W>0$，等号只有 $x=0$ 几乎处处时成立。

对上界，先证 $F$ 是 $G$ 的严格凹函数。在 $0\le x<1$ 展开二项式，
$$
     F=1-\sum_{k\ge1}a_k x^k,\qquad G=1+\sum_{k\ge1}b_k x^k,\qquad
     a_k,b_k>0,\qquad a_k/b_k=(4k-3)/3 .
$$
这是因为系数分别为 $\binom{\alpha}{2k}\binom{2k}k/4^k$，$\alpha=1/2$ 或 $3/2$。$-F'/G'$ 是以 $k b_k x^{k-1}$ 为权的上述比值的平均，随 $x$ 严格递增。直接展开导数，指标 $k>l$ 的配对项符号由 $(k-l)(a_k/b_k-a_l/b_l)>0$ 决定。故 $G$ 严格递增，$F$ 关于 $G$ 严格凹。取唯一的 $x_0$ 使 $G(x_0)=\mathbb E G(x)$，得
$$
            \mathbb E F(x)\,\mathbb E G(x)\le J(x_0),                  \tag{5}
$$
等号迫使 $x$ 几乎处处为 $x_0$。

临界点方程是 $-F'/G'=F/G$。左边从 $1/3$ 严格增加，右边从 $1$ 严格减少。$x\uparrow1$ 时 $G'$ 有界，$-F'$ 趋于无穷，因为 $\theta=\pi$ 处 $1+\cos\theta$ 二次为零。故两边恰相交一次。于是 (5) 的最佳上界是 $K_\delta$。

真实 $x$ 至多比 $x_\delta$ 大 $O_\delta(\varepsilon)$，由[局部半轴估计](Envelope.zh.md)即知。把它截到 $x_\delta$，两个函数的平均只改变 $O_\delta(\varepsilon)$。这证明带误差的上下界。若趋于某一端点，取 $x$ 的分布的任意弱收敛子列，(4) 与连续性使极限分布达到等号。由等号的唯一性，它只能是相应的单点分布。故有文首的依概率收敛。

反过来，$J$ 在 $[0,\min(x_\delta,x_*)]$ 上取遍整个区间。选定相应的 $t$，由[全周期稿第 7 节](Envelope.zh.md)的构造可以使整条轨道上的局部轴比一致趋于 $t$，并保持 $\min |S|>\delta A^2$。端点用单侧逼近。每张图都可选取为原始、无镜面、普通根且点集孤立。由 (4) 即得可实现性。

## 4　与随时间运动的高频极限比较

原项目 [L1 至 L3](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/Completion.zh.md) 也给出 (1) 的一个直接解释。设原序列的频率尺度为 $K_j\to\infty$，归一化应力有正下界。每个曲率零点都是简单零点。在零点上快相位关于弧长的导数严格为正，所以快相位绕数就是拐点数的一半 $M_j$。它在整个时间段不变。相位周期满足 $\mathcal P=\lim\gamma P M_j/K_j^2$。若 $X_a=r\xi$ 为相位极限，原有的能量与长度恢复定理分别给出
$$
 \lim\frac1{2K_j^3}\int k_j^2ds=\int_0^{\mathcal P} r^{-1}da,\qquad
 \lim\frac{L_j}{K_j}=\frac1\gamma\int_0^{\mathcal P} r\,da .
$$
故在任一内部时间
$$
          \lim\frac{U_j}{16\pi M_j^2}
             =\left(\frac1{\mathcal P}\int r\,da\right)
                 \left(\frac1{\mathcal P}\int r^{-1}da\right).         \tag{6}
$$
下界 $1$ 来自相位密度，其等号表示该时刻密度均匀。[有效流刚性](../Length/PhaseRigidity.zh.md)的完整椭圆情形下，$da$ 正比于 $|Y_\sigma|^2d\sigma$，$r$ 正比于 $1/|Y_\sigma|$，所以 (6) 恰为 $J(x)$。这就把实际流的长度恢复、自相似解的整数计数和椭圆上的两个矩联系起来。对一般的时间依赖极限，只由 (6) 不能推出 (5) 的上界。这里使用的椭圆结构来自额外的动力学。

## 5　数值的复核范围

[短程序](window.py)只使用 Python 标准库的有理数。对 $\alpha=1/2,3/2$，相邻项系数绝对值之比为
$|(\alpha-2k)(\alpha-2k-1)|/(4(k+1)^2)$，小于一。故在第 $n$ 项后，值和导数的尾项分别由 $x^{n+1}/(1-x)$ 及它的导数控制。程序在两个有理端点验证 $J'$ 的严格符号，得到
$$
          0.92790589099798631<x_*<0.92790589099798632 ,
$$
再利用 $F$ 递减、$G$ 递增验证 (2)。极值公式、所有周期的一致估计及可实现性均由解析论证给出，尚未整体验证为 Lean 定理。
