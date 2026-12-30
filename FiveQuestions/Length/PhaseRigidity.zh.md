# 有效流的椭圆刚性与收敛

[原有相位方程](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/Research/LongChords/PhaseCoordinates.md) · [原有相似运动分类](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/Research/LongChords/PhaseEllipses.md) · [原曲线的应力判据](Stress.zh.md)

原来的分类从一个假设出发，即粗尺度曲线只做相似运动。本文在应力起伏小的范围内去掉这个假设。速度沿切线的分量和沿法线的分量缺一不可。前者使相位密度向前扩散，后者使切向角向后扩散。把这两者放在一起，唯一不受衰减估计控制的频率是每转两次，恰好对应椭圆的两个形状参数。

## 1　陈述

固定 $c>0$、相位周期 $\mathcal P>0$。在 $0<t<\infty$ 考虑周期曲线
$$
  V=X_a=r\xi,\quad |\xi|=1,\qquad X_t=-c r^{-2}(\xi/r)_a .             \tag{1}
$$
只要求每个内部紧时间区间上 $X_t,X_{aa}\in L^2$，$X_a$ 关于时间在空间 $L^2$ 中连续，$r$ 有正下界和有限上界，方程几乎处处成立。用横线表示空间平均。假设
$$
   \overline r=O(t^{1/4})\quad(t\to\infty),\qquad
   |r/\overline r-1|\le\delta\quad\text{几乎处处}.                     \tag{2}
$$

**定理。** 存在绝对常数 $\delta_*>0$。若 $\delta\le\delta_*$，则在几乎所有时间切片上，$\xi$ 有同一个非零转数。记它的绝对值为 $n$。对每个 $n$ 存在 $\delta_n>0$，若再有 $\delta\le\delta_n$，则

* $t^{-1/4}X$ 收敛到固定的 $n$ 重非退化椭圆，允许为圆。收敛在相位坐标的 $H^1$ 和一致范数中成立，误差为 $O(t^{-\eta})$，某个 $\eta>0$。
* 若 $\liminf_{t\downarrow0}\overline r(t)=0$，则轨道从头到尾就是
  $$
                         X(a,t)=O+t^{1/4}Y(a)
  $$
  其中 $O$ 为固定点，$Y$ 为上述椭圆。没有另外的转动或相位漂移。

第一个断言也适用于只有未来半条时间轴的解。转数指有效方程中应力方向的转数。这里不作任何关于原始曲率零点数的假设。$n$ 的上界可以换成 $\limsup \overline r/t^{1/4}$ 和 $\mathcal P,c$ 给出的上界，见下文。$\delta_n$ 未取成与转数无关的常数。

## 2　在原有弱正则性下提升角度

记 $\xi^\perp$ 为逆时针转九十度，$p=\xi_a\cdot\xi^\perp$，$H=X_t$。由 $V_t=H_a$ 有
$$
 \begin{split}
 r_t&=c[(r^{-4}r_a)_a+r^{-3}p^2],\\
 (-1/r)_t&=c[(r^{-6}r_a)_a+2r^{-7}r_a^2+r^{-5}p^2].                 \tag{3}
 \end{split}
$$
这里可把作用在 $V$ 上的函数在每个紧时间段对应的紧圆环之外作光滑延拓，使一、二阶导数有界。将 $V,H$ 同时作时空光滑化，用散度形式分部积分，再用 $V_a,H$ 在 $L^2$ 中的强收敛通过乘积即可。

仅由 $V$ 的空间迹非零并不能直接断言转数在时间上不变。下面给出需要的局部控制。固定一个内部时刻，以该时刻的 $\overline r$ 为单位量度 $V$，把时间单位改为该值的四次方除以 $c$。由均值连续性，在一个时间邻域中可设 $c=1,\ |r-1|\le 3\delta_*$。取半径 $\ell$ 的抛物柱，即空间半径 $\ell$，时间半径 $\ell^2$，双倍柱留在这个邻域内。将 (3) 第二式乘截断积分。左边减去常数后作时间分部积分，第一项用 $r^{-6}r_a=(-1/(5r^5))_a$ 作两次空间分部积分，也可减去常数。这给出
$$
             \iint_{\rm 柱} (|V_a|^2+|H|^2)\le C\delta_*\,\ell .       \tag{4}
$$
绝对常数只来自固定的截断与 $r$ 的上下界。

取空间半径 $\ell$ 上光滑的非负加权平均，记为 $v(t)$。空间 Poincaré 不等式控制 $V-v$ 的均方。由 $V_t=H_a$，有
$|v'|\le C\ell^{-3/2}\|H(\cdot,t)\|_{L^2(\text{空间区间})}$，故 $v$ 在该柱的振幅至多 $C\sqrt{\delta_*}$。于是 $V$ 在柱上相对某一常向量的均方至多 $C\delta_*$。取固定光滑非负抛物核和充分小的 $\delta_*$，由 $|V|\ge1-3\delta_*$ 知相应的光滑化 $V_\ell$ 模长至少 $1/2$。覆盖后，对每个内部紧时间段及所有充分小的 $\ell$ 都成立，回到原单位时可固定时间尺度因子于各小段分别光滑化。

在每段上取 $V_\ell$ 的辐角提升 $\theta_\ell$。这些提升的空间导数强收敛到 $p$，所以转数由整数性在小尺度上稳定。在分布意义下
$$
 (\theta_\ell)_t=\partial_a(g(V_\ell)\cdot H_\ell)
                 -\partial_a(g(V_\ell))\cdot H_\ell,\qquad
 g(V)=\xi^\perp/r .
$$
右端两部分中的乘积分别在 $L^2$ 和 $L^1$ 中收敛。第二个乘积极限为零，因为
$g_a=-p\xi/r-r_a\xi^\perp/r^2$ 与 $H=c r_a\xi/r^4-cp\xi^\perp/r^3$ 正交。于是辐角提升减去线性绕行项后，空间平均的时间振幅趋零。选好 $2\pi$ 的整数倍并取子列使均值收敛，再用空间 Poincaré 不等式，得到真正的提升
$$
                         \theta_t=-c(r^{-4}\theta_a)_a .               \tag{5}
$$
各段重叠时，两个提升的导数相同，差为常值 $2\pi$ 整数倍，故可拼成全局提升。

## 3　一个向后扩散的角度不能任意增长

设 $m=\overline r$，先在原来的空间变量中用 $ds/dt=c/m^4$。记 $z=r/m$，$\theta=k a+\psi$，$k$ 是有符号的空间平均角速度，吸收一个常角后 $\overline\psi=0$。则
$$
 (\log m)_s=\overline{z^{-3}(k+\psi_a)^2},\qquad
 \psi_s=-(z^{-4}(k+\psi_a))_a .
$$
由 (2)，$s$ 的未来端为无穷，且 $\log m$ 至多随 $s$ 线性增长。对 $\psi$ 作能量估计，得到
$$
          (\overline{\psi^2})_s\ge \overline{\psi_a^2}-C\delta^2 k^2 .
$$
分部积分合法，因为 $\psi_s\in L^2_{\rm loc}H^{-1}$，$\psi\in L^2_{\rm loc}H^1$。如果某时刻 $\overline{\psi^2}>C\delta^2 k^2(\mathcal P/2\pi)^2$，Poincaré 不等式使超过阈值的部分向未来指数增长，违反上面的线性控制。特别是 $k=0$ 会迫使切向恒定，与闭合矛盾。并且 $(m^4)_t\ge 4ck^2/(1+\delta)^3$，给出定理中所说的转数限制。

反射坐标使 $k>0$。以下改用 $x=k a$ 和 $ds/dt=ck^2/m^4$，故 $x$ 的周期是 $2\pi n$。仍用 $s$ 表示新时间，撇号改指 $x$ 导数。由上述估计及其在单位时间段的积分，
$$
 \sup_s\|\psi\|_2\le C_n\delta,\qquad
 \sup_s\int_s^{s+1}\|\psi'\|_2^2\,ds\le C_n\delta^2 .
$$
新方程为
$$
 \begin{split}
 (\log m)_s&=\Lambda=\overline{z^{-3}(1+\psi')^2},\\
 z_s&=(z^{-4}z')'+z^{-3}(1+\psi')^2-\Lambda z,\\
 \psi_s&=-(z^{-4}(1+\psi'))'.                                      \tag{6}
 \end{split}
$$
若 $m$ 在过去趋零，则新时间向过去也无限。否则在有限长的区间上从已知未来端向前回推，用同一角度能量不等式可得 $\int\Lambda\,ds$ 有限。

## 4　两个自由方向全由椭圆给出

在 $(z-1,\psi)=(0,0)$ 处线性化，两分量均取空间零均值，得
$$
 L(u,v)=(u''-4u+2v',\ -v''+4u').
$$
频率 $\kappa=j/n\ne0$ 处的矩阵为
$$
      \begin{pmatrix}-4-\kappa^2&2i\kappa\\
                       4i\kappa&\kappa^2\end{pmatrix},
 \qquad {\rm tr}=-4,\quad \det=\kappa^2(4-\kappa^2).                  \tag{7}
$$
因此只有 $\kappa=\pm2$ 有零特征值，零特征空间实维数为二。记投影到该空间、沿其余谱空间投影的算子为 $\Pi_0$。它只用两项傅里叶系数。

(6) 有一个精确平衡点曲面 $e(b)$，用 $U=(z-1,\psi)$ 记状态，局部可取 $b=\Pi_0 U$ 为参数。具体地，令 $D$ 取实对称无迹二阶矩阵，模长小，设
$$
 Y(\sigma)=(I+D)(\cos\sigma,\sin\sigma),\qquad
 x_\sigma=|Y_\sigma|^2/\overline{|Y_\sigma|^2}^{\,\sigma}.
$$
分母为 $\sigma$ 上的平均。取 $z$ 与 $1/|Y_\sigma|$ 成正比且平均为一，用 $Y_\sigma$ 的辐角减 $x$ 再减掉常数作 $\psi$。由 $Y_{\sigma\sigma}=-Y$，代入 (1) 配以四次根尺度就得到解，故该对是 (6) 的平衡点。也可直接沿用[相位椭圆的反向构造](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/Research/LongChords/PhaseEllipses.md)。取 $\sigma(0)=0$ 即可，角度常数可由旋转实现。这个构造光滑依赖 $D$。第一分量在零处的微分为 $-T_0(x)^T D T_0(x)$，$T_0=(-\sin x,\cos x)$。它张成二次谐波的全部两个实方向。微分又必在 $\ker L$ 中，故逆函数定理给出所称坐标。

## 5　同时排除稳定和不稳定方向

写 $b(s)=\Pi_0 U(s)$，$W=U-e(b)=(u,v)$，$\Pi_0W=0$。记
$$
       D_1=\|W\|_{H^1}^2,\qquad N_0=\|W\|_2^2 .
$$
由前几节，$|b|+\|u\|_\infty+\|v\|_2\le C_n\delta$。下面各常数允许依赖 $n$。我们将证明存在一个固定的实二次型 $B$ 使
$$
        |B(W)|\le C N_0,\qquad \frac d{ds} B(W)\ge c_1D_1             \tag{8}
$$
其中 $c_1>0$。该二次型允许正负两种符号。

先考虑线性部分。在 $|\kappa|>2$ 的全部高频上取 $B=\overline{-2u^2+v^2}$，这里和下文均先投影再代入。导数为
$$
           \overline{4(u')^2+16u^2+2(v')^2-16u v'} .
$$
它在逐频率上正定，行列式为 $8(\kappa^2-4)$，对固定 $n$ 一致控制高频 $H^1$ 范数。余下空间除去 $\ker L$ 后只有有限维，所有特征值实部严格为负，取
$B(W)=-\int_0^\infty\|\exp(\ell L)W\|_2^2\,d\ell$
即可使线性导数为 $\|W\|_2^2$。在零特征空间上把二次型延拓为零。

对非线性部分，记 (6) 后两行的右端为 $\mathcal F(U)$，用到 $\mathcal F(e(b))=0$。有
$$
 \mathcal F(U)-\mathcal F(e(b))-LW=\partial_x G+H_2+(H_1,0),\qquad
 \|G\|_2+\|H_2\|_2\le C\delta\sqrt{D_1},\quad \|H_1\|_1\le C D_1.     \tag{9}
$$
事实上通量里的主误差为 $(z^{-4}-1)u'$、$(z^{-4}-1)v'$，其余项由 $e(b)=O(\delta)$ 的光滑范数和标量泰勒公式控制。非散度项中，把 $z^{-3}(v')^2$ 和相应的均值项放到 $H_1$。其他项来自相减后的一次项，扣除线性化后系数均为 $O(\delta)$，这里用到 $\overline u=\overline{v'}=0$。特别地
$$
                  |b_s|\le C(\delta\sqrt{D_1}+D_1).
$$
在 $W_s$ 中还须减去 $e_b b_s$。导数 $B_W$ 的 $H^1$ 范数至多 $C\sqrt{D_1}$，第一分量的一致范数至多 $C\delta$，后者利用高频部分是对角的、低频只是有限和。故 (9) 与 $B_W$ 配对的绝对值至多 $C\delta D_1$。对 $e_b b_s$ 用 $\|B_W\|_2\le C\min(\sqrt{D_1},\delta)$ 得同一界。取 $\delta_n$ 足够小即得 (8)。相同的估计也给出 $|(N_0)_s|\le CD_1$。

这些二次型的链式计算在所给弱正则性下成立。有限频率的系数局部绝对连续。对高频二次型先作空间光滑化，散度项用 $L^2$ 强收敛，第一分量与 $L^1$ 源项配对时可把两次对称光滑化都移到有界的 $u$ 上，再用几乎处处收敛和控制收敛。利用 $L^2$ 时间连续性恢复端点值。这避免了对 $\psi'$ 作任何逐点假定。

## 6　从二次型回到运动

在整条时间轴上，(8) 与 $B$ 有界给出 $\int_{\mathbb R}D_1<\infty$。两个无穷端各有子列 $B\to0$，故 $B$ 恒为零，$W=0$。此时 $b_s=0$，由 (6) 得
$m^4=4ck^2\Lambda t$，其中用到了过去端的零极限。因 $X_a$ 等于显式相似运动的空间导数，(1) 使两个位置只差固定平移。

只有未来半轴时，令 $I(s)=\int_s^\infty D_1$。同样有 $B(+\infty)=0$，
$$
        c_1 I(s)\le -B(W(s))\le C N_0(s)\le -C I'(s)
$$
最后一个不等式几乎处处成立。因此 $I$ 指数下降，由 $|(N_0)_s|\le C D_1$ 得到 $N_0$ 也指数下降。把 $|b_s|$ 的上界在连续单位时间段上求和，得到 $b$ 指数收敛。于是 $U$ 在空间 $L^2$ 中、以及每个单位时间段的 $L^2_s H^1_x$ 中指数趋于一个平衡点。$\Lambda$ 与极限常数 $\Lambda_\infty>0$ 的差在单位时间段上的 $L^1$ 范数也指数趋零。

最后 $(\log m)_s=\Lambda,\ t_s=m^4/(ck^2)$，积分给出 $m e^{-\Lambda_\infty s}$ 趋于一个正数且
$m^4/t\to4ck^2\Lambda_\infty$，误差仍为指数级，必要时减小指数。角度提升的平均值固定，故 $t^{-1/4}X_a$ 在 $L^2$ 中以 $t$ 的负幂速度收敛到平衡椭圆的导数。为核对平移，取 $Z=X/m$，则
$$
          Z_s=-\frac1k z^{-2}(\xi/z)'-\Lambda Z .
$$
右边第一项的空间均值以单位时间 $L^1$ 指数收敛到平衡椭圆对应的常向量。这里由 $z$ 的上下界、角度的 $L^2$ 收敛、平衡点的光滑性和一阶导数的时空收敛直接得到。由于 $\Lambda$ 有正下界，对平均值的一阶方程积分，得到 $\overline Z$ 也指数收敛到平衡椭圆的平均值。这样就有 $H^1$ 和一致收敛。

## 7　如何用于原曲线

沿用原项目 [L1 至 L3](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/Completion.zh.md) 的序列及记号。若在 $0<t<\infty$ 的每个内部紧时间段都能应用相位极限，取相容子列和相位原点，得到 (1)，此时 $c=3\gamma$，$\gamma$ 为快振子的 $U_0^2/2$ 的周期平均值。应力模的归一化极限为 $r^{-2}$，实际长度除以频率尺度的极限为 $\mathcal P m/\gamma$。故例如
$$
        c_0 t^{-1/2}\le |S_j|/K_j^2\le C_0 t^{-1/2}
$$
在各个这样的时间段最终成立时，(2) 的增长条件与过去端的零极限自动成立。若每片上的最大、最小应力之比还足够接近 $1$，则 $z$ 的偏离至多是该比值平方根减一。用第 3 节的转数上界后只需对有限多个 $n$ 选择共同的小量。结论是相位极限一定为椭圆相似运动，原序列完全可以随时间改变形状。

这里的刚性针对极限，不能反推每一条实际曲线有镜面，也不能从一个固定物理时间段推出整条时间轴的结论。本文为解析证明，原项目对相位方程和相似运动分类的 Lean 核验不包含这里的弱提升与二次型论证。
