# 椭圆或直径，正应力相位流的晚时刻分类

[最远点判据](Radius.zh.md) · [热方程](Heat.zh.md) · [高应力自相似图形的直径](../Catalogue/Star.zh.md) · [长度上界问题](README.zh.md)

与[半径判据](Radius.zh.md)使用相同的正应力相位方程，允许方向角有任意转数和反向。以下结果不对未来应力加任何统一下界。

## 1　每个晚时刻都能看到什么

相位参数 $a$ 的周期是 $\mathcal P$，$Z$ 是四次根归一化后的位置，$\rho=|Z_a|^{-2}$。令
$$
 \tau=\tfrac14\log t,\quad K=\rho+|Z|^2,\quad
 M=\max_a K,\quad m=\lim_{\tau\to\infty}M,\quad
                   L_V=\int |Z_a|\,da .
$$
$L_V$ 是归一化可见曲线的长度，按实际遍历计。由[热方程稿](Heat.zh.md)可知极限 $m$ 存在且非负。

**定理一。** 设解存在于未来半轴。必有下列三种互斥的渐近行为之一。

1. **非退化椭圆。** 解在固定相位参数下光滑收敛到一张固定的 $|n|$ 重椭圆，$m=\mathcal P/(\pi |n|)$。
2. **完整直径。** $m>0$，且每个晚时刻都能找到一段相位，长度为 $\pi m/2$，其位置在均方意义下趋于直径的一次遍历。方向和起点允许随时间变化。这一段所携带的相位测度沿直径的密度趋近 $\sqrt{m-x^2}\,dx$。在整张曲线的任何点集极限中都能找到一条完整直径。闭圆盘的半径是 $\sqrt m$。
3. **收缩到一点。** $m=0$。这时 $Z,\rho$ 都一致趋于零，$L_V\to\infty$，方向角的总变差趋于无穷。

这是必要分类，未证明后两种行为均可由严格正应力的单条光滑轨道实现。在第二种情形，没有将其他相位段排除，也没有要求它们与所选直径平行。

精确地，第二种行为中，令 $l=\pi m/2$，在 $[0,l]$ 上以严格递增的换元
$$
       u=m\int_0^\sigma\sin^2 v\,dv,\quad 0\le \sigma\le\pi,\qquad
                         b_m(u)=\sqrt m\cos\sigma                      \tag{1}
$$
定义直径。则 $l\le\mathcal P$，且
$$
 \min_{\alpha\in\mathbb R/(\mathcal P\mathbb Z),\ |e|=1}
       \int_0^l |Z(\alpha+u,\tau)-b_m(u)e|^2\,du\longrightarrow0 .     \tag{2}
$$
点集结论指单向的逼近。每个充分晚的时刻，都有某个方向的整条直径距离曲线很近。

**定理二。** 对上述所有解，
$$
 m\le\frac{2\mathcal P}{\pi},\qquad
             \liminf_{\tau\to\infty} L_V(\tau)
                           \ge 4\sqrt{\mathcal P/\pi}.                 \tag{3}
$$
长度的常数最佳。任取一列相位周期相同、轴比趋零的单重椭圆即可逼近。若单条解的下极限恰等于此下界，则只能在第二种情形，且 $m=\mathcal P/\pi$。另外，若 $\limsup_{\tau\to\infty}\min_a|Z(a,\tau)|>0$，必为第一种情形。

## 2　任一时刻都能重新选择年龄

只考虑 $m>0$。由[半径判据](Radius.zh.md)，若没有第一种行为，便有
$$
               M-\max_a |Z|^2\longrightarrow0,\qquad \min\rho\to0.   \tag{4}
$$
尽管最远点上的应力趋于零，另一个相位点上却必须同时具有接近 $M$ 的 $K$ 和正的应力下界。下面的比较说明原因。

固定一个物理时刻，把年龄 $t$ 改成 $t+h$，其中 $h$ 是任意常数，只要求这个时刻的年龄为正。同时把中心移至任意固定点。新的最大值仍不增，且在未来无穷远仍趋于 $m$。最后一件事由 $Z,\rho$ 的有界性及年龄比趋于一直接得到。令 $\lambda=t/(t+h)$，把中心的移动量用当前的位置单位表示为 $z$，便有
$$
            \max_a\{\rho+\lambda |Z-z|^2\}\ge\sqrt\lambda\, m
                 \qquad(\lambda>0,\ z\in\mathbb R^2).                \tag{5}
$$
这里既可向过去移动时间原点也可向未来移动，只在当前及以后的时间里作比较。

在一段晚时间内令 $\epsilon>0$ 满足 $0\le M-m\le\epsilon$，取 $h=\sqrt\epsilon$。对 (5) 取 $z=0,\lambda=(1-h)^2$，选取达到左端的点。在这点上
$
 K\ge(1-h)m,\qquad
       |Z|^2\le\frac{M-(1-h)m}{h(2-h)}
            \le\frac{m+h}{2-h} .
$
因此只要 $h\le\min(1/20,m/12)$，每张切片都有一点满足
$$
                  \rho\ge m/3,\qquad M-K\le(1+m)\sqrt\epsilon.        \tag{6}
$$
这一步并不需要最远点的间隙。

## 3　有零极限时的加权对数估计

沿用[热方程稿](Heat.zh.md)的记号，撇号为 $\partial_\sigma=\rho\partial_a$，$U=Z_\tau$，$p=\theta_a$。由[两端估计](TwoEnds.zh.md)的 (1) 及平方和恒等式，
$$
 \rho_\tau=\rho^2\rho_{aa}+\tfrac12\rho\rho_a^2-2\rho^3p^2+2\rho,
 \qquad K_\tau=\rho(\rho K_a)_a-2|U|^2,\qquad U=-Z-Z'' .             \tag{7}
$$
其中 $\theta$ 是 $Z_a$ 的方向角。固定未来起点，写 $C$ 为 $M$ 的一个上界。第一式积分，得到任一单位时间段 $J$ 上
$$
 \int_J\int\left(\tfrac32\rho\rho_a^2+2\rho^3p^2\right)da\,d\tau
                    \le 3C\mathcal P .
$$
而 $Z'=\sqrt\rho\,(\cos\theta,\sin\theta)$，故
$|Z''|^2=\rho\rho_a^2/4+\rho^3p^2$。从而
$$
                   \int_J\int |U|^2 da\,d\tau\le C_1 .              \tag{8}
$$

取 $J=[s,s+1]$，$\epsilon\in(0,1)$ 满足 $M(s)-m\le\epsilon$。令
$$
      F=M(s)+\epsilon-K,\qquad f=\log(F/D),\qquad D=e^4(C+1).
$$
有 $\epsilon\le F\le C+1$，$f\le-4$。[半径估计](Radius.zh.md)用的是 $\log F$，在最远点处不再有间隙时，改用 $\rho f$。分部积分给出
$$
 \begin{aligned}
 \frac d{d\tau}\int\rho f\,da
   =\int\bigg[&\rho^3 f_a^2-3\rho^2\rho_a f_a
         +2\rho\frac{|U|^2}{F}\\
       &+f\big(2\rho-\tfrac32\rho\rho_a^2-2\rho^3p^2\big)\bigg]da .
 \end{aligned}                                                       \tag{9}
$$
例如，$\rho_\tau f$ 的二阶项贡献 $-2\rho\rho_a^2 f-\rho^2\rho_a f_a$，$\rho F_\tau/F$ 的二阶项贡献 $\rho^3 f_a^2-2\rho^2\rho_a f_a$。由 $-3\rho^2\rho_a f_a\ge-\rho^3 f_a^2/2-9\rho\rho_a^2/2$，上式给出
$$
          \int_J\int\left(\rho^3 f_a^2+\rho\frac{|U|^2}{F}\right)
                        da\,d\tau\le C_2(1+|\log\epsilon|).            \tag{10}
$$
没有除以最小应力。即使有些地方应力非常小，这个估计仍控制任一正应力分支的内部。

## 4　从一处接触沿相位向两边延伸

给定趋于无穷的任意一列时刻 $s_j$。取 $\epsilon_j\to0$ 满足上述条件，$H_j=|\log\epsilon_j|\to\infty$。先固定一个很短的 $0<h<1$。由 (8)、(10) 和第 3 节的第一个积分界，可以在 $[s_j,s_j+h]$ 取 $t_j$，使这张切片满足
$$
 \int(\rho\rho_a^2+\rho^3p^2)\,da\le C_h,\qquad
 \int\left(\rho^3 f_a^2+\rho |U|^2/F\right)da\le C_h(1+H_j).          \tag{11}
$$
以下所有切片先取在 $t_j$。由于 $\rho^{3/2}$ 在 $H^1(da)$ 一致有界，取子列后 $\rho_j$ 一致趋于连续函数 $\rho_\infty$。由 (4) 其零集非空。选 (6) 的点，取极限为 $a_*$，有 $\rho_\infty(a_*)\ge m/3$。沿相位圆展开，记包含 $a_*$ 的 $\{\rho_\infty>0\}$ 分支为 $I$。其长度至多 $\mathcal P$，两端的值均为零。

在包含 $a_*$ 于内部的任意紧子区间 $I_0\subset I$ 上，原序列 $\rho_j$ 有一致正下界。由 (11) 和柯西不等式，
$$
              \operatorname{osc}_{I_0} f_j
                               \le C_{h,I_0}\sqrt{1+H_j}.
$$
在 (6) 选出的点有 $f_j\le-H_j/2+C_3$。故 $F_j$ 在 $I_0$ 一致趋于零，且速度满足
$$
                 \int_{I_0}|U_j|^2\,da\le
                       C_{h,I_0}(1+H_j)\max_{I_0}F_j\longrightarrow0 .
$$
利用 (11)，$Z_j$ 在任一这样的区间上有一致 $H^2$ 界。对角取子列得局部 $C^1$ 极限 $Z_\infty$。改用 $\partial_\sigma=\rho_\infty\partial_a$，由 (7) 便得
$$
 Z_\infty''=-Z_\infty,\quad |Z_\infty'|^2=\rho_\infty,\quad
                        |Z_\infty|^2+|Z_\infty'|^2=m .
$$
换元也可直接对 $(\rho_j Z_{j,a})_a=(-Z_j-U_j)/\rho_j$ 取分布极限。任一端趋近时导数的模趋于零，所以 $\sigma$ 在两端都有限，非零的周期振子不可能在无穷端导数趋于零。两端之间导数不消失，故它是从一个静止点到相邻静止点的简谐运动。这恰为 (1)，因为 $da=\rho_\infty d\sigma$，且 $\rho_\infty=m\sin^2\sigma$。由此 $|I|=\pi m/2$。

这与高应力自相似曲线中的[直径极限](../Catalogue/Star.zh.md)来自同一常系数方程。这里按相位取样，所以在直径两端的权重趋于零。在极限直径本身上改用可见弧长取样则是均匀长度，这里没有断言原序列在两端不存在额外的弧长集中。

## 5　回到指定时刻和原有点集

在 $I$ 内局部收敛且位置一致有界，故在整个 $I$ 上有 $L^2$ 收敛。不需要端点处的导数控制。由 (8)，
$$
                     \|Z(s_j)-Z(t_j)\|_2^2\le C_1 h .
$$
因而 (2) 左侧在 $s_j$ 的上极限至多 $C_1h$。这里可先对实现上极限的子列应用上面的论证。令 $h\downarrow0$ 便得 (2)。相位质量公式只须对 (1) 作换元，$|du/dx|=\sqrt{m-x^2}$。

对 (2) 中取得最小值的方向 $e$，若直径上有点与整张曲线相距至少 $\eta>0$，由 $b_m$ 的一致连续性，至少有一个长度具有固定正下界的相位区间，其位置误差不小于 $\eta/2$。这与 (2) 矛盾。故正反两个端点和整条直径都能同时逼近。取点集极限时再对方向取子列即可。若 $m=0$，则 $|Z|\le\sqrt M$ 且 $L_V\ge\mathcal P/\sqrt M$。由分部积分 $L_V\le\sqrt M\int|\theta_a|\,da$，定理一的最后一种结论也成立。

## 6　长度常数

第一种情形有 $m=\mathcal P/(\pi |n|)$，第二种情形由 $|I|\le\mathcal P$ 也得 (3) 的第一项。第一种情形下极限的半轴为 $A,b>0$，$A^2+b^2=m$。由平方根的严格凹性，
$$
 |n|\int_0^{2\pi}\sqrt{A^2\sin^2\sigma+b^2\cos^2\sigma}\,d\sigma
                           >4 |n|\sqrt m\ge 4\sqrt{\mathcal P/\pi}.
$$
取 $|n|=1$ 并令 $b$ 趋零，便说明最佳性。

第二种情形下，按第 5 节在各时刻取方向 $e$，坐标 $x=Z\cdot e$ 的最小和最大值趋于 $-\sqrt m,\sqrt m$。闭曲线要来回走过这整个坐标区间，且 $|dx|\le ds$。这里 $s$ 是 $Z$ 的弧长。于是
$$
 \begin{split}
 \liminf L_V &\ge4\sqrt m,\\
 L_V-\frac{\mathcal P}{\sqrt M}
   &=\int\big(1-\sqrt{\rho/M}\big)\,ds\\
   &\ge2\int_{\min x}^{\max x}\big(1-\sqrt{1-x^2/M}\big)\,dx
                                     \longrightarrow(4-\pi)\sqrt m .
 \end{split}
$$
第二行用了 $da=\sqrt\rho\,ds$。若 $m>\mathcal P/\pi$ 用首式。若 $0<m\le\mathcal P/\pi$，用 $\mathcal P/\sqrt m+(4-\pi)\sqrt m$，它在这个范围严格递减。两式给出 (3)，并确定了等号所需的 $m$。最后，第二种情形的直径经过原点，第三种情形一致收缩，两者都使 $\min_a|Z|\to0$。定理二证毕。

本篇只对相位方程本身给出上面的分类与长度**下界**。能否对原始流无条件控制相位的产生、方向的反复折返及应力为零的区段，仍关系到 $t^{1/4}\log t$ 的普遍上界问题。
