# 由弧长看到的椭圆分布，哪些方向会留下

[轴比趋零时的联合分布](DiameterLaw.zh.md) · [整张图的极限](Envelope.zh.md) · [所有角度路径与实现](Arcs.zh.md) · [能量常数](EnergyWindow.zh.md) · [原项目的对数增长例子](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/README.md)

本篇在 $\min|S|/\max|S|\to t_0^2>0$、$A^2=\max |S|\to\infty$ 的条件下工作，允许转数和周期任意增长。没有选定一个特殊的起点。位置 $Z=X_{\rm plane}/(A\sqrt{3\gamma})$，沿弧长均匀取一点，即考虑概率测度 $\lambda_A=Z_*(ds/L)$。

## 1　非选定的方向会均匀化

用[整张图稿](Envelope.zh.md)的局部轴比 $t$，方向 $\alpha=\arg\mathcal A/2\bmod\pi$。当 $t=1$ 时方向任意指定。令
$$
   c(t)=\sqrt{\frac{1+t_0^2}{1+t^2}},\qquad
      \lambda_{t,\alpha}
          =\text{半轴为 }c(t),\,t c(t)\text{ 的椭圆旋转 }\alpha
                          \text{ 后的归一化弧长概率}.
$$
记 $\overline\lambda_t$ 为 $\lambda_{t,\alpha}$ 对 $\alpha\in[0,\pi]$ 的均匀平均。它具有旋转不变性，半径分布为
$$
 \frac{\displaystyle\int_0^{2\pi}
     \delta_{c(t)\sqrt{\sin^2\theta+t^2\cos^2\theta}}\,
                 \sqrt{\cos^2\theta+t^2\sin^2\theta}\,d\theta}
      {\displaystyle\int_0^{2\pi}\sqrt{\cos^2\theta+t^2\sin^2\theta}\,d\theta}.
$$
取 $\lambda_A$ 的任意收敛子列，再使轴比的分布 $\operatorname{Law}_{ds/L}(t)$ 收敛到 $\rho$。$\rho$ 支撑在 $[t_0,1]$。

**定理。** 该子列的位置概率极限为
$$
     \boxed{\displaystyle
        \int_{t\ne t_*}\overline\lambda_t\,d\rho(t)
           +\rho(\{t_*\})\int\lambda_{t_*,\alpha}\,d\mu(\alpha)}       \tag{1}
$$
其中 $\mu$ 是角度圆上的某个概率。因而方向不均匀只能由选定轴比的**正比例弧长**留下。在一段弧上见过选定轴比还不够。

如果局部轴比依弧长概率趋于常数 $t_0$，则 (1) 是完整的可实现清单。对 $t_0\ne t_*$，极限必为 $\overline\lambda_{t_0}$。对 $t_0=t_*$，任意 $\mu$ 都能实现，甚至只用无镜面、普通且分别孤立的图形。这两类实现分别由[固定轴比邻域的构造](Envelope.zh.md)与[路径定理第 3 节](Arcs.zh.md)得到。若 $\rho$ 本身不是点质量，这里只给必要的分解，未断言任意混合比例都可取到。

## 2　从方向漂移得到测度不变性

置 $\varepsilon=A^{-2}$，用慢时间 $\sigma$，取其归一化 Lebesgue 概率 $d\sigma/\Sigma$。先让慢时间下 $(t,\alpha)$ 的联合分布在紧空间上弱收敛到 $\eta$。用 $T=\pi/\omega$ 表示平均半周。在固定的 $0<t<1$ 紧子区间内，将局部轴比及方向换成由整张图稿第 5 节的复修正量 $\mathcal C$ 读出的
$$
        \widehat\alpha=\tfrac12\arg\mathcal C,\qquad
        \widehat t=
         \sqrt{\frac{E_0-|\mathcal C|/(3\gamma)}
                      {E_0+|\mathcal C|/(3\gamma)}},
            \qquad E_0=1+\min |S|/A^2 .
$$
这两量与 $(t,\alpha)$ 相差 $O(\varepsilon)$，故在所用区间的极限分布不变。关键在于 $E_0$ 在每条曲线上都是同一个常数。由该稿式 (8)，一慢半周后
$$
 \begin{split}
   \widehat t(\sigma+T)-\widehat t(\sigma)&=O(\varepsilon^3),\\
   \widehat\alpha(\sigma+T)-\widehat\alpha(\sigma)
       &=\varepsilon^2 B(t)+o(\varepsilon^2),
 \end{split}
$$
其中
$$
 B(t)=\frac{\pi\,\mathscr Q(3\gamma(1-t^2)^2/(4t^2))}
                      {4\omega\sqrt{3\gamma}\ c(t)^4 t^2}
$$
只在 $t=t_*$ 为零。误差在每个上述紧区间上一致。整张图稿的式 (8) 允许任意起点，故可以对起点积分。

取关于轴比紧支撑于 $(0,1)$、在角度上周期为 $\pi$ 的光滑测试 $H$。将 $H(\widehat t,\widehat\alpha)$ 在支撑区间之外延拓为零，在稍大正则区中作上述比较即可。若 $\sigma$ 或 $\sigma+T$ 任一处对差有贡献，两点都落在较大的正则区内，由有界慢时间的局部平均可知。以 $\sigma$ 平移 $T$ 保持整圈积分不变。将测试之差除以 $\varepsilon^2$ 并取极限，得到
$$
                        \int B(t)H_\alpha(t,\alpha)\,d\eta=0 .
$$
对 $t\ne t_*,1$ 的任意紧子区间，用 $B$ 除去系数，对角度正余弦逐项测试。因非零 Fourier 系数全为零，在这些轴比处，条件角度分布几乎处处为均匀分布。$t=1$ 无需方向信息。论证没有把随周期数累积的相位误差估为小量。

## 3　从慢时间换到弧长

设 $H$ 连续且只测试平面位置。对每个起点，向前取 $2T$ 的慢时间。由有界慢时间平均，
$$
  \frac1{2T}\int_\sigma^{\sigma+2T} H(Z)\sqrt w\,d\sigma'
         =b(t)\int H\,d\lambda_{t,\alpha}+o(1),\qquad
    b(t)=\frac{c(t)}{2\pi}\int_0^{2\pi}
                   \sqrt{\cos^2 u+t^2\sin^2u}\,du .
$$
这里 $w=|S|/A^2$，$\sqrt w$ 为实际弧长的权重。误差一致，这是平均方程的解在这一段上保持一致近似、$H$ 在紧集上一致连续的结果。$t$ 趋于一时椭圆成为圆，方向不再影响结果，故公式延拓到圆端。对所有 $\sigma$ 积分，再除以 $H=1$ 时的值，得位置概率极限等于以 $b(t)d\eta/\int b\,d\eta$ 混合的椭圆概率。同样对连续轴比测试取平均，得此权重的 $t$ 边际就是 $\rho$。加权没有改变其他轴比上的角度条件分布，(1) 得证。

这个推论与[能量窗口](EnergyWindow.zh.md)互相补充。例如当 $U/(16\pi M^2)$ 趋于其中的整体最大值 $K$ 时，轴比依概率趋于 $t_{\rm opt}$，而 $t_{\rm opt}\ne t_*$，所以极限位置概率必具有旋转不变性。尺度仍由两端应力之比决定，未要求每个局部椭圆都具有同一轴比。
