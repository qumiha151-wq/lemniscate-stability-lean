# 只用长度上界提取高频相位

[允许零应力的证明](ZeroStress.zh.md) · [方向测试](DirectionalTests.zh.md) · [原项目的相位与标记](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/Research/LongChords/MacroscopicPhase.md)

## 1　定理

考虑 $0\le t\le T$ 上任意一列光滑的闭合平面自由弹性流，$K_j\to\infty$。这次只要求
$$
                          L_j(t)\le C K_j .                             \tag{1}
$$
既不要求应力有上下界，也不要求初始弯曲能有上界。$K_j$ 可以直接用该物理时间段上的最大长度作选取，只要它趋于无穷。

取任意内部起点 $a>0$。在 $[a,T]$ 上用原项目的时钟，即把物理时间的增量加上 $E_j/K_j^3$ 的损失，再除以整段的总增量，得到单位区间。这里 $E_j=\frac12\int k_j^2ds$。取子列后，物理时间与 $E_j/K_j^3$ 在此时钟上一致收敛，分别记极限为 $t(\tau),m(\tau)$。在 $m>0$ 部分有[连续位置、图测度和相位不等式](ZeroStress.zh.md)的结论，因而
$$
             \mathcal P(\tau)=\int\sqrt{m(\tau)|X_y|}\,dy
                         \quad\text{不增}.                            \tag{2}
$$
$X_y$ 指空间 BV 导数的密度。$m=0$ 部分把相位定义为零，仍然不增。$m>0$ 时如果 $t(\tau)$ 在某个初段停在 $a$，这段也包括在结论内。对有界切片损失的移动时刻，在 $m>0$ 部分仍有原稿的实际相位恢复式。若另有 $\sup_j E_j(0)/K_j^3<\infty$，下文第 8 节说明如何从物理初端开始理解结论。

证明的两个困难分别发生在应力很大与很小时。应力很大时，要证明快振子的力投影不会被短暂的尖峰改变。应力很小时，要证明方向测试的误差可在时间上积分。下面先处理前者，再改进方向测试。

## 2　不用任何应力界的切片估计

以下略去下标 $j$。用原项目的记号
$$
 \epsilon=K^{-2},\quad \sigma=s/K,\quad D=\partial_\sigma,\quad
 \ell=L/K,\quad u=k/K,\quad p=k_s/K^2,\quad e=u^2/2,
$$
$$
 f=F/K,\quad F=k_{ss}+k^3/2,\qquad
 W=eT+pN,\quad S=|W|,\quad H=\max S,\quad
 M=\int e\,d\sigma=E/K^3,\quad d=\int f^2d\sigma .
$$
本文第 2 至第 5 节的 $d$ 是物理时间的归一化切片损失，$\alpha d$ 才是时钟损失。$M_t=-d$。基本关系为
$$
   \epsilon Du=p,\qquad \epsilon Dp=-u^3/2+\epsilon f,
           \qquad DW=fN,\qquad \int T\,d\sigma=0 .
$$
故 $M=\int (W-W(0))\cdot T\,d\sigma\le \ell^{3/2}\sqrt d$，由此
$$
                         M(t)\le C^3/t .
$$
现在先在 $t\ge a/2$ 上工作。常数可以依赖 $a,C,T$，与 $j$ 无关。

**最大应力。** 有
$$
       H\le C_1\big(d^{1/3}+\epsilon^{1/4}d^{3/8}\big),\qquad
               \int S^2\,d\sigma\le C_2(H+\epsilon\sqrt d).            \tag{3}
$$
第二个估计由分部积分直接得到 $\int S^2=3\int e^2-\epsilon\int uf$。证明第一个估计。取 $H$ 的一个最大点为零，作
$$
               z=\sqrt H\,\sigma/\epsilon,\qquad U=u/\sqrt H .
$$
则 $|U|\le\sqrt2,\ |U_z|\le1$，在 $S\ge H/2$ 的区间有 $U^4/4+U_z^2\ge1/4$。因此在任何这样的长度为 $b\le1$ 的区间上，
$\int U^2dz\ge c_1 b^3$。若某点 $|U|\ge b/4$，直接用 Lipschitz 界。否则导数绝对值大于 $1/3$ 且同号，用两两差的平方即可。长度 $b\ge1$ 时分成长度介于 $1/2$ 和 $1$ 的小段得到 $c_2 b$。

曲线闭合给出 $\int |k|ds\ge 2\pi$，所以 $z$ 的周期至少为 $2\pi/\sqrt2$。取充分小的绝对常数 $\rho$，令 $l=\rho H^2/d$。若 $l\ge\ell$，全圆上 $|W-W(0)|\le\sqrt\rho H$。此时上面的长段估计给出 $M\ge c_3 H\ell$，却有 $M\le\sqrt\rho H\ell$，矛盾。故 $l<\ell$。在从零开始长度 $l$ 的弧上仍有 $|W-W(0)|\le\sqrt\rho H$。用刚才的长短段估计得到
$$
                M\ge c_4 H l\min(1,Hl^2/\epsilon^2).
$$
代入 $l$ 和 $M$ 的上界即得 (3)。此论证同时说明在 $H\ge c_0\epsilon^{-2}$ 且 $d\le C_0\epsilon^{-6}$ 的切片上，一段 $\sigma$ 长度 $O(\epsilon^2)$ 的弧承载至少固定正量的 $M$。在最后一句中由 (3) 有 $H\le C'\epsilon^{-2}$，可直接在长度 $c'\epsilon^2\le l$ 上用上述估计，$c'$ 依赖 $c_0,C_0$。


## 3　用演化式控制极短时间的尖峰

只在本节用原来的物理弧长。取纯法向运动 $-FN$。由 $k_t=-F_{ss}-k^2F$、$[\partial_t,\partial_s]=-kF\partial_s$ 得
$$
 F_t=-F_{ssss}-\tfrac52 k^2F_{ss}-5kk_s F_s
                    -(3k_s^2+4kk_{ss}+\tfrac32 k^4)F.
$$
求 $\int F^2ds$ 的导数，弧长变化项为 $\int kF^3$。用 $F=k_{ss}+k^3/2$ 展开最后一项，把 $kk_{ss}F^2$ 中的二阶导数分部积分一次。除去 $-2\int F_{ss}^2$，剩下各项用
$$
       C\int\left(k^2 F_s^2+|kk_sFF_s|+(k_s^2+k^4)F^2\right)ds
$$
控制。代入 $k^2\le2K^2 H,\ |k_s|\le K^2 H$ 与 $\int F_s^2\le\|F\|_2\|F_{ss}\|_2$，由 Young 不等式吸收最高阶，即得
$$
                     d_t\le C\epsilon^{-2}H^2d .
$$
在 $d\ge\epsilon^{-6}$ 时，(3) 的第二个幂次较大，故
$$
              d_t\le C\epsilon^{-3/2}d^{7/4},\qquad
              (d^{1/4})_t\le C\epsilon^{-3/2}d.
$$
由 $M(a/2)$ 有界，在 $[a/2,a]$ 有一点 $d$ 有界。从这点以后每次上穿 $\epsilon^{-6}$，在其上的整个区间内积分最后一式，利用 $\int d\,dt\le M(a/2)$，得到 $d^{1/4}\le C_a\epsilon^{-3/2}$。所以在 $[a,T]$ 上
$$
       \epsilon^6 d\le C_a,\qquad H\le C_a d^{1/3},\qquad
               \int S^2 d\sigma\le C_a d^{1/3}.                       \tag{4}
$$
后两式来自 (3)。这个估计只用到弯曲能和长度，也允许曲线在一小段上重复很多次。

## 4　通过弯曲能时钟取极限

用 $\Delta_j=T-a+M_j(a)-M_j(T)$，$\tau=(t-a+M_j(a)-M_j(t))/\Delta_j$，$\alpha_j=dt/d\tau=\Delta_j/(1+d_j)$。$\alpha_j$ 和 $\alpha_jd_j$ 都有上界，物理时间与能量的一致子列极限如第 1 节所述。写 $\alpha=t'(\tau)$，$B=\{\alpha>0\}$，$\widehat d=-m'$。在 $m>0$ 的任意闭子区间上，记
$$
           \mu_j=e_j+\epsilon_j^2,\qquad m_j=\int\mu_jd\sigma,\qquad
           dy=\mu_jd\sigma/m_j,\qquad g_j=d\sigma/dy .
$$
$m_j$ 与 $M_j$ 之差小于等于 $C\epsilon_j^2$。取[原稿 L4](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/Research/LongChords/PhaseThroughZeros.md)式 (4) 的同一坐标平移，位置除以 $K_j$，初时均值用固定平移归零。下面核对原稿中用到应力上界的环节。为便于引用，写出精确的速度式
$$
  (X_j)_\tau=q_j(X_j)_y+R_j+\epsilon_j\partial_y P_j,\qquad
  R_j=-\frac{\alpha_j g_j}{m_j}\big((3e_j+\epsilon_j^2)N_j+2p_jT_j\big)f_j,
  \quad P_j=\frac{\alpha_j}{m_j}u_j T_j f_j .
$$
$q_j$ 的有界性及其导数的测度公式仍成立，误差只需 $\epsilon\alpha_j\int|u f|d\sigma\le C\epsilon$。由 (4) 和 Cauchy 不等式
$$
 \begin{split}
  \int |R_j|dy&\le C\left(\alpha_j\int(S_j+\epsilon_j^2)^2d\sigma
                                     \right)^{1/2}\le C\alpha_j^{1/3},\\
  \int |P_j|dy&\le C\sqrt{\alpha_j}(H_j+\epsilon_j^2)\le C,\qquad
  \int g_j|P_j|dy\le C\sqrt{\alpha_j}.
 \end{split}                                                         \tag{5}
$$
这里 $H_j=\max S_j$。后两式都用了 $\int u^2d\sigma=2M$。所以 $X_j$ 关于时钟在 $L^1_y$ 中一致紧，空间总变差不超过 $C$。以下均在此意义的同一子列极限上工作。若 $m$ 降到零，用闭区间穷尽 $m>0$ 的部分即可。

对任意 $d_j$ 一致有界的移动切片，(4) 恢复了所需的应力上界。用原稿 L4 第 1 节的切片论证得连续应力 $W$、几乎处处非零的 $S$ 和
$$
                 Z=m W/S^2\quad\text{在 }S>0 .
$$
还有 $\gamma\int\sqrt{S_j}d\sigma\to\int\sqrt{m|Z|}dy$。$\gamma$ 是单位振子 $U''=-U^3/2,\ U(0)=\sqrt2,\ U'(0)=0$ 的 $U^2/2$ 周期平均。因 $Z$ 几乎处处决定连续的 $W$，同一时刻有界损失的不同子列给出的 $W$ 相同。

$\alpha_j$ 弱星收敛到 $\alpha$，故几乎处处在 $B$ 上有 $\limsup_j\alpha_j>0$。取上述代表，在 $B^c$ 上置 $W=0$。每个 $\lambda>0$ 下，几乎处处在 $B$ 上有
$$
               {\bf1}_{\alpha_j\ge\lambda}
                              \|W_j-W\|_{C_y}\to0 .
$$
这是逐时刻的陈述。若该指示函数无限次为一，极限应力也具有由 $\lambda$ 决定的上界。$B^c$ 上 $\int\alpha_j\to0$。由此对每个有界连续截断 $\chi$ 有 $\int\alpha_j\|\chi(W_j)-\chi(W)\|_{C_y}d\tau\to0$，先取固定 $\lambda$ 再令其趋零。代表的可测性可由 $Z$ 反演和空间光滑化得到。又 $\alpha_j\sup S_j^2\le C\alpha_j^{1/3}$，对截断后弱星取极限得到 $\alpha\sup S^2\le C$，并有 $\alpha_j W_j\rightharpoonup\alpha W$。这里不要求无权的 $\sup S^2$ 在时间上可积。

取带标记 $(u,p,T)$ 的 $\Lambda_j=\alpha_jd\sigma d\tau$ 及 $f_j\Lambda_j$。标记落在越来越大的紧集之外时，由 (4) 必有 $\alpha_j$ 一致趋零。这两测度在该处的时间密度分别受 $C\alpha_j,C\sqrt{\alpha_j}$ 控制。故可提取极限 $\Lambda,F_*\Lambda$，且 $F_*^2\Lambda$ 投影不超过 $\nu=\lim\alpha_j f_j^2 d\sigma d\tau$。截断论证给出 $eT+pN=W$ 在极限测度上成立。具体可测试 $\chi(W_j)$ 与同一 $\chi(W)$ 的差，后一函数可在 $L^1_\tau C_y$ 中逼近，因为时间边际一致有界。$\Lambda$ 在 $B^c$ 上为零。

测试快空间导数时先取标记紧支撑，$\epsilon \partial_\sigma$ 作用于 $y$ 测试的误差为 $O(\epsilon)$。极限在每个非零应力上是原稿的唯一振子不变概率 $\pi$，这里可用随 $S$ 截断的测试，因 $S$ 在快运动中不变。$e\Lambda$ 投影等于 $\alpha m\,dy\,d\tau$，尾部用 $\alpha_j M_j$ 即可。于是 $S>0$ 时 $\Lambda$ 的投影密度为 $\alpha m/(\gamma S)$。又由 $\alpha_j\partial_y W_j=\alpha_jg_jf_j N_j$ 得到原稿的导数公式和绝对连续性，特别是损失下界
$$
    \nu\ge\alpha\gamma S
          \left(\tfrac32 S_x^2+3S^2|\xi_x|^2\right)dx\,d\tau,\qquad
                      x=m y,\quad \xi=W/S.                            \tag{6}
$$
以上尚未辨认 $R$。这一环节要用到力与振子的相关性。


## 5　为什么力投影中没有遗漏集中项

不能直接把原来的三次测试延用到无界应力。先取任意 $u$ 紧支撑、角度 $\vartheta$ 周期的光滑 $h(u,\vartheta)$，其中 $T=(\cos\vartheta,\sin\vartheta)$。沿切向速度为 $V$ 的归一化曲线，精确地有
$$
 \epsilon(gh)_t=g[-\epsilon^2 h_uD^2f-\epsilon h_\vartheta Df
                        +(u h-u^2 h_u)f+\epsilon D(Vh)] .
$$
取光滑紧支撑时空测试 $\phi(y,\tau)$，右边乘 $\alpha_j$，分部积分。置
$$
   D_0=p\partial_u-(u^3/2)\partial_p+u\partial_\vartheta,\qquad
       L_h=-D_0^2 h_u+D_0h_\vartheta+uh-u^2h_u .
$$
得到
$$
                   \int \phi L_h f_j\,d\Lambda_j=o(1).                \tag{7}
$$
事实上左边时间导数分部积分只用到 $\epsilon\int g\,dy=O(\epsilon)$。右边两次快导数在 $h_u$ 上还产生 $-\epsilon h_{uu} f^2$，误差由时钟总损失控制。在 $|u|\le R$ 上，$D\phi$ 有界，$\epsilon D^2\phi=O_R(1+|p|)$。运输项用
$$
          \alpha_j V D\phi=(m_j q_j-\alpha_j p f+
                            \epsilon\alpha_j u Df)\phi_y/m_j .
$$
再把 $Df$ 分部积分一次。所有落在测试上的误差之和受常数乘
$\epsilon[1+\alpha_j d_j+\alpha_j\int(1+|p|)|f|d\sigma]$
控制，由 (4) 一致趋零。

这时 $|L_h|\le C_R(1+p^2){\bf1}_{|u|\le R}$。为处理 $p^2 f$，取非负光滑截断 $\chi$，在 $[-R,R]$ 上等于一，原函数 $J$ 有界。由 $\epsilon Du=p$，
$$
       \int\chi(u)p^2d\sigma
         =\int J(u)(u^3/2-\epsilon f)d\sigma
         \le C_R(\sqrt H+\epsilon\sqrt d).
$$
故在 $d\ge1$ 时
$$
    \alpha_j\int_{|u|\le R}p^4d\sigma
      \le C_R\alpha_j H^2(\sqrt H+\epsilon\sqrt d)
      \le C_R(d^{-1/6}+\epsilon d^{1/6})\le C_R'.                      \tag{8}
$$
在 $d\le1$ 时直接有界。配合 $\alpha_jd_j\le C$，(7) 中主项在每个时刻的总变差均有统一上界。

再固定几乎任一 $\tau\in B$。沿任一 $d_j(\tau)\to\infty$ 的子列，(8) 左边必趋零。确实，若 $\epsilon_j^6 d_j\to0$，末行就够了。否则可取子列使 $\epsilon_j^6d_j$ 有正下界。此时一定有
$$
                            \epsilon_j^2 H_j\longrightarrow0 .
$$
若非如此，第 2 节末尾给出 $\sigma$ 长度趋零、$y$ 长度有正下界的弧。其上 $X_j$ 的振幅趋零。取弧端点和一个位置的收敛子列，由同一时刻 $L^1_y$ 的位置收敛知 $X$ 在一个非空开区间几乎处处为常数。可是在该时刻另有有界损失的子列，因而 $Z$ 几乎处处非零。这就矛盾。把 $\epsilon_j^2 H_j\to0$ 代入 (8) 的第一个界，利用 $d_j\asymp\epsilon_j^{-6}$，仍得左边趋零。子列论证给出完整结论。

现在 (7) 中 $S$ 大于任一截断的尾部在 $B$ 上都能依次去掉。若逐点的上极限不随截断趋零，就能选出 $S$ 的最大值趋无穷且尾部不消失的子列，必有 $d_j\to\infty$，违反刚证的结论与 Cauchy 不等式。关于时钟的积分使用 (8) 的统一上界。严格说，先由 (7) 和统一时间密度界把时空测试扩充到时间上可测有界、空间上连续的函数，因而可乘 $\mathbf1_B$。紧标记上的极限同样容许这些测试。去掉截断对极限测度也合法，由先取有限的环带再用单调收敛即可。无需在 $B^c$ 上辨认三次相关量。

由此在 $B,\ S>0$ 上，几乎处处有 $\langle L_h F_*\rangle_\pi=0$。取可数族 $h=u^3\chi_n(u)h_0(\vartheta)$，$\chi_n$ 在 $[-n,n]$ 上等于一，$h_0$ 遍历 $C^2$ 中稠密的光滑角函数。在每条有限应力轨道上选择足够大的 $n$。这时余下的是[原项目第 4 节](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/Research/LongChords/MacroscopicPhase.md)的角算子，按该节的显式逆公式得到
$$
    \langle (3eN+2pT) F_*\rangle_\pi=3\gamma S\langle N F_*\rangle_\pi.
$$
因此由 (5) 及小 $\alpha_j$ 部分的统一估计，$R_j$ 的极限密度为
$$
              R=-3\alpha\gamma S W_x \text{ 在 }B,\qquad
                              R=0\text{ 在 }B^c .
$$
$S=0$ 上的标记项为零。(6) 与 $\alpha\sup S\le C$ 保证 $\int |R|^2dx$ 在时钟上一致有界。

最后，用 $\epsilon\int(1+g)|P_j|dy\to0$ 和 (5) 在[图测度方程](ZeroStress.zh.md)中取极限。$R_j$ 乘有界且空间变差一致有界的测试时，先舍去 $\alpha_j<\lambda$ 的部分，误差 $O(\lambda^{1/3})$。其余切片上应用原 L4 第 2 节末的短区间估计 $\int_I|R_j|dy\le C_\lambda\sqrt{|I|+\epsilon_j}$。故可先光滑化测试再通过强 $L^1$ 极限，最后使尺度和 $\lambda$ 依次趋零。这样得到了带位置标记的损失方程，允许使用存活路径的收缩恒等式。


## 6　方向估计的常数可以不依赖切片上的最大应力

现在只讨论第 4 节得到的一个极限切片。写 $\mathcal D=\int S|W_x|^2dx$，$\alpha\mathcal D\le C\widehat d$。$S$ 在单个切片上有界，但这个界依赖于切片。下面说明[方向测试稿](DirectionalTests.zh.md)的引理怎样改到常数只依赖于总变差、圆长范围和固定测试参数。仍用该文的 $G,B$ 和测试 (1)，此时 $B(l)$ 是函数，勿与时刻集合混淆。固定任意 $\Lambda\ge1$，改用
$$
    G_\Lambda(v)=\min_{0\le l\le\Lambda}(B(l)+lv),\qquad
    l_0=\min(\Lambda,G'(1/S)),\qquad A=\sqrt S\,W .
$$
$G_\Lambda$ 及 $l_0/S$ 在 $S>0$ 上一致有界，$l_0$ 对 $|A|$ 的 Lipschitz 界也一致。取 $H_0>1+B(0)+\sup_{S>0}(l_0/S)$ 作为方向测试稿的 $H$。该文第 3 节上界和下界的证明均成立，把目标值换成 $\int G_\Lambda(1/S)$ 即可。对下界中 $H_0S$ 很大时的测试，$\Psi$ 已在整条实轴定义，实际测试仍被 $l$ 截断。若投影在邻域中变号，比较 $|A|$ 和其振幅所用的不等式不含 $S$ 上界。由此同样得到
$$
       \int |l'|^2\le C_\theta(\mathcal D+\eta/h^2),
       \quad |\{l>H_0S\}|\le C_\theta(h^2\mathcal D+\eta),
       \qquad \eta=h^4 .                                             \tag{9}
$$
极小点一致收敛与 $P$ 的 $L^1$ 极限也不变。余下要处理 $\int S|P'|^2$ 中的两部分。

**在障碍上。** 令 $G'(v_\Lambda)=\Lambda$。存在只依赖于固定测试参数的 $C_0,C_1$，使得当 $\operatorname{dist}(x,x_0)\le C_1h$ 上 $S>C_0$ 时，极小点满足 $l(x_0)=\Lambda$。取 $C_0>4/v_\Lambda$。选 $[0,\Lambda]$ 中的光滑隆起函数 $\beta$，支撑在上述邻域，中心值为 $\Lambda$，满足
$$
         |\beta'|\le1/h,\qquad 2\theta h^2|\beta''|\le v_\Lambda/4 .
$$
把固定隆起函数伸长即可。以 $\tilde l=\max(l,\beta)$ 替换 $l$。方向目标的增量至多为 $\int(\tilde l-l)/S$，因为新极大点裁剪至旧障碍后可行，且改变处没有奇异导数。$B$ 项的增量至多为 $-v_\Lambda\int(\tilde l-l)$。惩罚的增量至多为
$$
   2\theta h^2\int\beta'(\tilde l-l)'dx
                   \le (v_\Lambda/4)\int(\tilde l-l)dx
$$
由平方的凸性和分部积分得到。因此极小性迫使 $\tilde l=l$。

令 $\mathcal M$ 为 $|A'|$ 的中心极大函数。若 $S(x)>2C_0$ 且 $l'(x)\ne0$，在导数存在处必有 $l(x)<\Lambda$。附近 $C_1h$ 内存在 $S\le C_0$ 的点，故 $\mathcal M(x)\ge c S(x)^{3/2}/h$。于是此处 $S|l'|^2\le C\mathcal M^2$。其余部分使用 (9)。由 $\int\mathcal M^2\le C\mathcal D$ 得到障碍上的加权界。

**离开障碍。** 对方向测试稿第 5 节取
$$
   H_1>2H_0+21+\Lambda,\quad K>4H_1^{3/2},\qquad
                 r\le h\min(1,s^{3/2}),\quad s=S(y) .
$$
这里 $K$ 是测试的常数。仍取满足 $\int_{10I}|A'|\le s^{3/2}/4$ 的最大允许半径，选不交子族。$s\le1$ 的全部论证直接适用，因为只用到 $11r/h\le11s$ 和 $10I$ 上的局部可比性。$s>1,\ r<h$ 时原来的第一类估计仍成立，$s h^{-4/3}r^{1/3}\le s^3/r$。$s>1,\ r=h$ 时只有第三类，因 $l\le\Lambda<H_1$，无投影零点的方向在 $5I$ 只能取障碍。其余方向按原式用两次角度测度估计，费用至多
$$
           C s h^{-4/3}r^{1/3} V_I^2
             \le C s^{-2} r\inf_I\mathcal M^2\le C\int_I\mathcal M^2 .
$$
这里 $V_I$ 是 $10I$ 上的方向总变差。综上，若 $P$ 是所有方向的测试平均，则
$$
                    \int S|P'|^2\le C_\theta(\mathcal D+h^2) .        \tag{10}
$$
常数不含切片的应力上界。

## 7　时间不等式

按[相位稿](ZeroStress.zh.md)第 3 至第 5 节作收缩比较，(10) 给出
$$
           \left|\int P'\cdot R\right|\le
                C_\theta\alpha\sqrt{\mathcal D}\sqrt{\mathcal D+h^2}
                     \le C_\theta'(\widehat d+\alpha).
$$
所以该稿式 (13) 可用新的 $l_0$ 对每一固定 $\Lambda$ 成立。令 $\theta\downarrow0$。$v=1/S$ 大于 $v_\Lambda$ 时计算不变。当 $0<v<v_\Lambda$ 时，$G_\Lambda(v)=B(\Lambda)+\Lambda v$。于是
$$
 \begin{split}
    vG_\Lambda'-G_\Lambda-2v^2G_\Lambda''&=-B(\Lambda)<0,\\
    2vG_\Lambda'-G_\Lambda&=\Lambda v-B(\Lambda)
                    \le 2v_\Lambda G'(v_\Lambda)-G(v_\Lambda)\le0 .
 \end{split}
$$
在分界的等值集上 $S_x=0$ 几乎处处，角向系数连续。故只保留 $v>v_\Lambda$ 的非负耗散，最后令 $\Lambda\uparrow\infty$，得相位稿式 (14) 全式。再令 $\kappa\downarrow0$ 得 (2)。$\mathcal P\le\sqrt{m\,\operatorname{Var}X}\le\sqrt{m C}$，故 $m$ 降到零时的延拓也成立。若 $m$ 从起点即为零，(2) 按定义成立，无须提取位置。

## 8　初时的处理

若初始 $M_j$ 也一致有界，可直接取 $a=0$ 定义时钟。$M$ 的单调性使 (3) 从零时起成立。初段可能没有 (4)，此时 (3) 给出 $H\le C(1+d)^{3/8}$、$\int S^2\le C(1+d)^{1/2}$。所以 (5) 中 $\int |R_j|dy$ 的上界可以换成 $C\alpha_j^{1/4}$，另两条仍有统一界。整个初段的紧性、带标记图方程和路径收缩照旧。在 $t(\tau)=0$ 的初段有 $\alpha=0$ 几乎处处，故 $R=0$，相位稿式 (12) 只需保留 $\theta\widehat d$。在 $t>0$ 上用任意内部起点的第 3 至第 7 节论证。其常数可以依赖起点，但 (10) 和第 7 节的时间可积上界不依赖于它。故比较可跨过初段。若需在整段获得 $R$ 的平方可积性，直接用 $\alpha_j\sup S_j\le C$ 通过截断取极限，再用 (6)。这就证明了从物理初端起的版本。

这里的单调性是任意固定物理时间段上**高频极限**的性质。切片相位恢复要求该列切片的归一化损失有界。由极限不等式本身，尚不能把原曲线的有限频率误差在无限多个时间段上求和。
