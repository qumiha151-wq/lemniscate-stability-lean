# 转数可以增长的三图形定理

[二次范围的定理](Quadratic.zh.md)借助[反演和正系数估计](Coefficients.zh.md)将非圆紧区间的条件放宽到 $m\ge C n^2$，三图形计数相应放宽到 $M\ge C N^2$。

[圆盘上两个角的公式](DiskReturns.zh.md) · [一致共振估计](Resonance.zh.md) · [允许极长周期时的反例](Rotating.zh.md) · [固定转数时的结论](README.zh.md)

取原始的闭合自相似平面浸入，按相似、镜像、重参数取商。生成元归一化为 $a+ib,\ a^2+b^2=1,\ a>0$。记 $A^2=\max|S|$，$N$ 为转数绝对值，$2M$ 为拐点数，$U=L\int k^2\,ds$。本篇的高应力条件为
$$
                        A>A_0,\qquad \min |S|\ge d A^2 .             \tag{1}
$$
选定轴比 $t_*\simeq0.38035$ 是[漂移函数](README.zh.md) $f$ 的唯一零点。

**定理。** 给定 $0<d<t_*^2$，存在常数 $A_0,C>0$，使所有正整数 $M,N$ 满足
$$
                              M\ge C N^3                              \tag{2}
$$
时，(1) 内有给定 $M,N$ 的图形数精确等于
$$
           \begin{cases}
                3,&\gcd(M,N)=1,\\
                0,&\gcd(M,N)>1.
           \end{cases}                                                \tag{3}
$$
三种都满足 $b=0$，有镜面对称，每个拐点均为简单拐点。其支撑周期的结构如下。$q$ 是最短支撑周期在整圈中的重复次数，亦为图形的旋转对称群阶数。

| 图形 | $q$ | 一次支撑内的拐点数 | 支撑转角 |
|---|---:|---:|---:|
| 趋于圆的高频支 | $M$ | $2$ | $2\pi N/M$ |
| 两种趋于同一选定椭圆的支 | $\gcd(M,2)$ | $2M/q$ | $2\pi N/q$ |

趋于圆的一支有拐点，并非圆的重复覆盖。两条椭圆支的差别可以由对称标记读出，见[原项目的标记分类](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/ThreeShapes.md)。其中一条的支撑返回在扣除沿参数的一维后为双曲型，另一条为椭圆型。二者的四维闭合行列式都不为零。双曲型的那张图在[单向点集逼近](../Tube/README.zh.md)下也孤立。这里讨论沿曲线行走一圈的常微分方程返回谱，没有推论出原弹性流的时间稳定性。

**等价尺度下的反射推论。** 任给 $d>0$，只要 (1) 成立，$A_0$ 充分大且 $N\le c_d A$，就有镜面对称与 $b=0$。因此当应力比下界固定时，允许旋转率非零的[反例](Rotating.zh.md)至少需要转数与 $A$ 同阶。没有证明这条下界是最佳的。对 $d>t_*^2$，在同一整数范围内只剩下互素时的一种圆极限图形，等号 $d=t_*^2$ 不作张数断言。

## 1　如何由两个整数决定全部候选

由[全周期公式 (2)](../Catalogue/Envelope.zh.md)，在 (1) 中 $N>0$ 且
$$
            M/N\asymp_d A^2 .
$$
故 $(2)$ 使 $N/A$ 一致小，且增加 $C$ 可使它任意小。反过来，$N\le c_d A$ 时，由同一公式可满足 (2)。

**短支。** 每个快振子周期都在支撑中重复时，截面参数 $\varepsilon=1/|S_{\rm section}|$ 给出唯一的正转角解支，且其转角是
$\varepsilon P\sqrt{3\gamma}/3+O(\varepsilon^2)$，在零点有非零导数。这是[短周期定理](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/ShortPeriodClassification.md)第 1 节的局部隐函数，不依赖整圈的 $N$。因 $N/M$ 一致小，解转角 $2\pi N/M$ 得唯一一张。原始性要求 $\gcd(M,N)=1$，反之互素就足够。应力比趋于一，镜面标记由反演得到。

**其余支撑。** $q$ 次支撑重复后闭合，故 $M=qm,\ \alpha=2\pi N/q$ 且 $\gcd(N,q)=1$。由 (2)，$M=O_d(A^3)$，可用[圆盘定理](DiskReturns.zh.md)。由其 (11) 与 $N=O(A)$，有
$$
        qn=2N,\qquad \gcd(m,n)=1,\qquad
             \frac{\sqrt{\min|S|}}{A}\longrightarrow t_* .
$$
确实 $(qn)^3/M^2=O_d(N/A^4)=o(1)$，整数偏差只能为零，$f(1)\ne0$ 又排除了圆端点。于是 $q=\gcd(M,2N)$，由 $\gcd(N,q)=1$ 得 $\gcd(M,N)=1$ 且 $q=\gcd(M,2)$。所有这些收敛均对满足要求的序列成立。

在 $t_*$ 周围取一个小紧区间，仍有 $t^2>d$。此时
$$
         n\sqrt{\frac{n}{mP}}=\sqrt{\frac{8N^3}{P M q^2}} .
$$
取 $C$ 大使[共振定理](Resonance.zh.md)适用。每个标记只有两支，都有镜面且 $b=0$。在每支上要解的方程是 $\alpha=n\pi$。由于 $f(t_*)=0,\ f'(t_*)\ne0$，一致的一阶导数估计使每支恰有一根。给定互素的 $M,N$，取上表的 $q$ 后，$m=M/q,\ n=2N/q$ 互素，故这些根也都确实给出原始图形。平均方程给 $A^2\asymp M/N$，增加 $C$ 可令所构造的三张图同时超过 $A_0$。若要求的 $d>t_*^2$，则上述非短支全被排除。

一次支撑平移总给出图形的转动。反过来，非圆解析曲线的原始参数化由图像决定到起点及方向，正转数排除保向平面转动结合参数反向。故该转动来自支撑平移，群阶确为 $q$。这些解的极限使用 $X/(A\sqrt{3\gamma})$。$N=O(A)$ 时，由[全周期的角度估计](../Catalogue/Envelope.zh.md)，非短支的整幅图只趋于同一轴比的单椭圆，可先消去整体平面转动。

## 2　同一椭圆极限的两种返回谱

本节在[共振稿](Resonance.zh.md)的紧轴比区间工作，沿用其变量。固定 $m,n$，用 $t$ 或等价的 $j_0$ 标记两条对称支。这里的谱结论并不要求 $f'\ne0$，只有最后的闭合行列式使用这个导数。

### 旋转参数的变化也不能消失

在共振稿 (2) 的解图上，$\Lambda(s)$ 有两个简单零点。记 $B_s=\partial_s\beta,\ L_s=\partial_s\Lambda$ 在两个零点的取值。则
$$
  B_s\ne0,\qquad |L_s|\le C_1\ell^3|B_s|,\qquad
             B_s\text{ 在两个零点符号相反}.                          \tag{4}
$$
这里 $s$ 为平均时钟，$\ell=\sqrt{\varepsilon}$。为核对这点，先在 $\beta=0$ 使用反演。实域中两作用量的所有非零频在各固定阶导数上指数小，反向作用量增量是正向的相反数。于是记 $\bar d_{\rm act}=(\bar d_e,\bar d_j)$，有
$$
 2|\bar d_{\rm act}(e,j,0)|
       \le O(\varepsilon^2)|\bar d_{\rm act}(e,j,0)|+O(e^{-c_2/\varepsilon}).
$$
这使用两端作用量坐标的距离至多为左边的一半加指数小量，且均值导数 $O(\varepsilon^2)$。因此这两个均值也指数小，一阶导数同样如此，可在稍大的实域利用二阶有界和差分得到。故均值解的 $\beta_m$ 指数小，第二行的 $e,j$ 偏导也指数小。由[平均公式 (11)](README.zh.md)，
$$
      h_\beta:=\partial_\beta(\varepsilon^{-2}\bar d_e)(\mathbf c_m)
                =-2\pi j_0/(3\omega)+o(1)
$$
离零有正距离。

共振稿 (12) 中对能量行保留首项，按该稿 (10)、(11) 的同一估计，得到
$e_n=\ell^2 a_n(A_m/C_m+O(n\ell))$。均值线性化中其余未知数至多为 $a_n$ 乘 $\ell^{-1}$ 的固定次幂，故第二行单独给出
$$
 \left(\frac{\ell}{C_m}\right)^n [x^n y^0]\beta
        =-\frac{a_n}{h_\beta\ell^2}
                   \left(\frac{A_m}{C_m}+O(n\ell)\right).
$$
与共振稿 (13) 比较，两列系数的比值有 (4) 中的量级。$\beta$ 与 $\Lambda$ 同样为奇函数，Cauchy 尾界仍对一阶导数成立，故有 (4)。

### 在一维切向的商上作比较

以 $\mathcal P_\beta$ 表示商去平面转动后的 $n$ 步半周映射，再扣去准确的截面平移 $na_0$。在线性化中它与快周期的 $m$ 步返回共轭。令 $p=p(s,j_0)$ 为共振稿解图上第零站的三维输入，以下只在 $\Lambda=0$ 处求导。写
$$
 L=D\mathcal P_0-I,\qquad v=p_s,\qquad w=p_{j_0},\qquad e_2=(0,1,0)^t .
$$
所用坐标顺序为 $s,e,j$。由 (2) 解图，
$$
              Lw=0,\qquad
              Lv=-B_s\,\partial_\beta\mathcal P_\beta|_0
                       +L_s\sum_{i=0}^{n-1} H_i e_3 .                \tag{5}
$$
$H_i$ 为从第 $i$ 步输出向后传到终点的导数矩阵，$e_3=(0,0,1)^t$。正号因每步真实输出的第三分量是下一站坐标加 $\Lambda$。

用 $\mathcal E$ 表示大小为 $O(e^{-c_3/\varepsilon})$ 的余量，允许减小 $c_3>0$。由均值解及其导数，$v=e_1+\mathcal E,\ w=(\mathcal E,O(\varepsilon),1+\mathcal E)^t$。在 $\beta=0$ 时每一步的矩阵仅第一行有非指数小的偏差，故
$$
 \begin{split}
     Le_2&=(-np'+O(n\varepsilon),\mathcal E,\mathcal E)^t,\\
     \sum_i H_i e_3&=(O(n^2\varepsilon),\mathcal E,n+\mathcal E)^t,\\
    \partial_\beta\mathcal P_\beta|_0
       &=(O(n\varepsilon+n^2\varepsilon^2),
                   n\varepsilon^2(h_\beta+o(1)),O(n\varepsilon^2))^t .
 \end{split}                                                          \tag{6}
$$
具体地，一步主矩阵为 $I+e_1(0,-p'+O(\varepsilon),O(\varepsilon))$，任意两个非恒等项相乘为零。其余指数小矩阵的累计影响由乘积展开有界于多项式倍的指数小量，因为 $n=O(\varepsilon^{-1/2})$。最后一行是将单步 $\beta$ 导数在剩余步数上传递再求和。

把 $w$ 方向商去，在 $(v,e_2)$ 的商基中，记 $\widehat L$ 为 $L$ 的诱导矩阵。由 (4) 至 (6)，$Lv$ 的第二个商坐标为
$$
                       -B_s n\varepsilon^2(h_\beta+o(1)).
$$
消去第三分量时，来自 $L_s$ 的相对误差至多 $O(\varepsilon\ell^3/\varepsilon^2)=O(\ell)$。第一商坐标至多为 $|B_s|$ 乘 $\varepsilon^{-1}$ 的固定次幂，故与 $Le_2$ 的第二商坐标相乘可忽略。于是
$$
                  \det\widehat L=-n^2 p'\varepsilon^2 B_s
                                          (h_\beta+o(1)).             \tag{7}
$$
它非零、指数小且两支符号相反，沿小标记区间不会变号。

原返回在反射下与逆映射共轭，可将标记换到反演固定点，或在循环移标后比较。行列式为正，因为每步在局部保向。所以三维返回行列式为一。沿 $w$ 有乘数 $1$，故二维商映射 $I+\widehat L$ 行列式也为一，迹为 $2-\det\widehat L$。由 (7) 一支的迹大于二，另一支的迹严格介于 $-2$ 与 $2$ 之间。这就证明了谱的区分。

在两条选定椭圆支上，先用共振稿 (2) 消去非均值分量及能量、旋转系数等变量。剩余两式为 $\Lambda=0$ 及总转角方程，未知量为 $s,j_0$。前者对 $s$ 的导数非零，沿其零支后者对 $j_0$ 的导数也非零，因 $f'(t_*)\ne0$。由消元得[四维闭合行列式](../Catalogue/Charts.zh.md)非零。此处将每个中间站视作独立未知量只加入前向传递方程，消去它们正好恢复真实返回方程，秩条件不变。由[点集孤立定理](../Tube/README.zh.md)，双曲型的那一张相对于任意其他闭合图形都孤立。对椭圆型的一张，[摆方程和局部计数](../Tube/ThreeTypes.zh.md)证明了极长周期的逼近确实发生，但不存在经过它的连续变形。

## 3　按总能量计数

把 $A_0,C,d$ 固定为定理中的常数。用 $\mathcal N(B)$ 表示满足 (1)、(2) 且 $U\le B$ 的原始图形数。令
$$
       J_*=J\left(\frac{(1-t_*^2)^2}{(1+t_*^2)^2}\right)
$$
其中 $J$ 是[能量与拐点数定理](../Catalogue/EnergyWindow.zh.md)中两个半整数矩的乘积。则
$$
 \boxed{\displaystyle
      \mathcal N(B)\ \sim\ \frac{9}{2\pi^2 C^{1/3}}\,
             \left(\frac{B}{16\pi}\right)^{2/3}
                                  (1+2J_*^{-2/3}) .}                \tag{8}
$$
这里按完整的原始遍历计能量，只数 (1)、(2) 中的图形。无需固定正的位置精度。

由圆盘估计及前述极限，圆极限支和两条椭圆支上的局部轴比分别一致趋于 $1,t_*,t_*$，因为 $M\to\infty,\ N\le(M/C)^{1/3}$ 使 $A\to\infty$。因此上述能量定理给
$$
                 U=16\pi M^2(K+o(1)),\qquad K=1,J_*,J_*
$$
依次成立。只需计算 $M\le X$ 且 $N\le(M/C)^{1/3}$ 的互素正整数对。用 Möbius 反演，公因子为 $h$ 的倍数时，写 $M=hu,\ N=hv$，则
$$
 \sum_{u\le X/h}\left\lfloor \frac{u^{1/3}}{C^{1/3}h^{2/3}}\right\rfloor
         =\frac{3 X^{4/3}}{4 C^{1/3}h^2}
                   +O_C(X/h+X^{1/3}/h).
$$
只需加到 $h\le(X/C)^{1/3}$。由 $\sum\mu(h)/h^2=6/\pi^2$，总计为 $9X^{4/3}/(2\pi^2 C^{1/3})+O_C(X\log(2X))$。把 $X=\sqrt{B/(16\pi K)}$ 分别乘 $1\pm\delta$ 作夹逼，再令 $\delta\downarrow0$，得到 (8)。

这个计数与[任意长周期的指数多图形](Rotating.zh.md)可以同时成立。一个限制了 $N$ 相对 $A$ 的大小，另一个允许在同一局部应力范围内任意增长支撑周期。两者都来自同一对作用量及其角度方程。上式中的阈值常数由一致估计的存在性给出，尚未计算一对可直接代入程序的最小整数阈值。
