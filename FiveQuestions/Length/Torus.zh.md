# 从初态出发的相位估计，不限制以后的长度

[有限长度版本](HighFrequency.zh.md) · [旧稿的多尺度能量估计](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/Research/Scale/Scale.tex) · [对实际流的推论](Bending.zh.md)

[后续取样比较](FreePeak.zh.md)在本文的极限上进一步控制最高应力和任意相位段的弯曲能。

## 1　为什么需要第二次紧性论证

仍考虑 $[0,T]$ 上的一列光滑平面闭合自由弹性流，$K_j\to\infty$。这次只要求
$$
            L_j(0)\le C K_j,\qquad E_j(0)\le C K_j^3 .                \tag{1}
$$
设 $L_j(0)/K_j\to l_0,\ E_j(0)/K_j^3\to m_0$。整个时间段的长度可以超出 $K_j$ 量级。仍可用[高频相位稿](HighFrequency.zh.md)的时钟从 $0$ 开始取极限。该稿第 2 节的 $\ell,M,\epsilon,d,u,p,e,f,W,S,H$ 和第 4 节的 $y,m_j,g_j,\alpha_j,q_j,R_j,P_j$ 记号在下文继续使用。极限时钟上的 $m$ 是 $M_j$ 的一致极限，$\alpha$ 是物理时间的导数，$B=\{\alpha>0\}$，$\widehat d=-m'$。

**结论。** 在 $m>0$ 的部分，几乎处处在 $B$ 上能恢复一个关于 $x=m y$ 连续的平面应力 $W$，$S=|W|$ 几乎处处非零。在 $S>0$ 上它局部绝对连续，$\xi=W/S$，且
$$
 \begin{split}
    \widehat d &\ge \alpha\gamma\int_{S>0} S
                      \left(\tfrac32 S_x^2+3S^2|\xi_x|^2\right)dx,\\
    \mathcal P&=\int_{S>0} S^{-1/2}dx\le \sqrt{l_0 m_0}.
 \end{split}                                                         \tag{2}
$$
其中 $\gamma$ 为振子的半平方均值。对上述良好时刻可取同一个全测子集，使 $\mathcal P$ 在其上非增。如果该切片 $S$ 处处为正，还有平面闭合条件 $\int \xi/S\,dx=0$。全过程只作一次子列提取。本文不声称极限有有限的平面总变差。

两个看似无关的障碍是低应力弧可以极长，以及原始的低应力弯曲能可能随时间累积。前一项通过把位置记在平坦环面上处理，后一项通过以前用于长度增长的多尺度估计处理。

## 2　多尺度估计中的初值可以改进

这里短暂用物理量。沿用[原项目 Scale 第 5 至 9 节](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/Research/Scale/Scale.tex)中的非负函数
$$
 P(R)=\int H_R e_{\rm phys}\,ds\bigg|_t+
                     \int_0^t\int H_R F^2\,ds\,dt,\qquad
     e_{\rm phys}=k^2/2,\qquad H_R=\zeta\left(R\int_{s-R}^{s+R} e_{\rm phys}\right).
$$
$\zeta$ 是在 $[0,a]$ 取一、从 $2a$ 起取零的非增截断，$a>0$ 是该稿的绝对常数。该处已得
$$
    0\le P(R)\le E_0,\qquad
   (1+K_0)P(R)\le \int I_{R/2}(0,s)\,ds+
                          K_0\int_0^1 P(bRz^4)\,dz.                   \tag{3}
$$
$E_0=E(0), L_0=L(0)$，常数 $K_0,b$ 为原稿的常数。我们证明仍用该稿的 $\beta\in(0,1/4)$ 时有
$$
          P(R)\le C E_0\left(\frac{\sqrt{L_0/E_0}}{R}\right)^\beta .   \tag{4}
$$

只改初值一项的估计。在原稿的单位窗口，$I$ 的非零部分满足 $A\le\delta$。该稿第 3 节
$Z_s=B A_s/|B|^2+O(1)$ 中的 $B$ 为局部平均切向，$|B|\ge1/2$。核 $\rho$ 满足 $|\rho'|\le C\sqrt\rho$，故
$$
 |A_s|\le C\sqrt A\left(\int_{s-1}^{s+1}e_{\rm phys}\right)^{1/2}.
$$
由第 5 节 $I=\chi A+h\langle UZ,Z_s\rangle$ 及 $U,Z,h$ 的界知
$|I|\le C[1+(\int_{s-1}^{s+1}e_{\rm phys})^{1/2}]$。伸回半径 $R/2$，用 Cauchy 不等式和周期性，即得
$$
            \int |I_{R/2}(0,s)|\,ds\le
                     C(L_0/R^2+\sqrt{L_0E_0}/R).
$$
记 $r_0=\sqrt{L_0/E_0}$。若 $q$ 是 $[0,R]$ 上 $q^\beta P(q)$ 的最大点，$q\le r_0$ 时用 $P\le E_0$。否则在 (3) 代入上界和 $P(bq z^4)\le(bz^4)^{-\beta}P(q)$。因为 $1+K_0-K_0 b^{-\beta}/(1-4\beta)>0$，有 $P(q)\le C E_0 r_0/q$。这证明了 (4)。初值改进本身也适用于原项目的希尔伯特空间版本。

回到本文的归一化。在任一 $d_j\le D_0$ 的切片上，每个固定 $0<\lambda\le1$ 有
$$
        \limsup_j\int_{S_j\le\lambda}e_j\,d\sigma
                                       \le C\lambda^{\beta/2} .       \tag{5}
$$
这里及下文对有界损失切片的上极限允许随 $j$ 移动。取物理半径 $R=c_0/(K_j\sqrt\lambda)$。相应的 $\sigma$ 半径为 $c_0\epsilon_j/\sqrt\lambda$，应力振幅由 $DW=fN$ 控制，在该半径内趋零。从 $S_j\le\lambda$ 的点出发，邻域上 $e_j\le2\lambda$，所以 $R\int_{s-R}^{s+R} e_{\rm phys}\le4c_0^2$。选 $4c_0^2<a$ 即可将其计入 (4)。除以 $K_j^3$ 后用 (1)，注意右侧只含 $L_0^{\beta/2}E_0^{1-\beta/2}$ 的正幂。极限常数与 $D_0$ 无关，但开始适用的下标可依赖 $D_0,\lambda$。

## 3　把位置先记在环面上

由 $|L_t|\le\sqrt{2E(-E_t)}$ 得到整个时间段上
$$
                 \ell_j\le C(1+\epsilon_j^{-1}).
$$
因此 $\epsilon_j^2\ell_j\to0$，坐标圆的 $m_j$ 与 $M_j$ 仍有同一个极限。高频相位稿 (3) 的证明只需 $M$ 上界和闭合，不需要 $\ell$ 上界。因此该稿 (3) 一直适用，(4) 可在每段正物理起点以后使用。速度式中的 $q_j$ 及其变差仍有一致界，$m_j(q_j)_y=\nu_{j,\tau}-\alpha_jd_j\,dy+O_{L^1}(\epsilon_j)$，$\nu_{j,\tau}=\alpha_j g_j f_j^2\,dy$。以下在 $m>0$ 部分的任意紧初段上论证。

取映射 $J:\mathbb R^2\to\mathbb R^4$，
$$
                 J(z)=(\cos z_1,\sin z_1,\cos z_2,\sin z_2),
           \qquad Z_j=J(X_j) .
$$
$X_j$ 已除以 $K_j$。$J$ 的微分是等距嵌入。精确速度式给出
$$
  (Z_j)_\tau=q_j (Z_j)_y+J'(X_j)R_j
     +\epsilon_j\partial_y(J'(X_j)P_j)
                  -\epsilon_j J''(X_j)[(X_j)_y,P_j] .
$$
$J'$ 和 $J''$ 都只依赖 $Z_j$。有
$$
 \int |R_j|dy\le C\alpha_j^{1/4},\qquad
                 \int (1+g_j)|P_j|dy\le C .                          \tag{6}
$$
如高频相位稿第 8 节计算，$R_j$ 中的 $\epsilon_j^2$ 项多用到
$\epsilon_j^2\sqrt{\alpha_j\ell_j}\le C\epsilon_j^{3/2}\sqrt{\alpha_j}$。$P_j$ 的两个界只用到了 $M_j$、$\alpha_j d_j$ 和 $\sqrt{\alpha_j}H_j$ 有界。

考虑测度 $\mu_j=m_jdy\,\delta_{Z_j}(dz)$。用 $H(y,Z_j)$ 测试，对 $q_j$ 输运项按空间分部积分。两项带 $\epsilon_j$ 的误差可由 (6) 控制，合计为 $O_H(\epsilon_j)$，因为 $|(Z_j)_y|\le g_j$。故 $\mu_j$ 在弱拓扑下对时钟一致紧，取一致弱极限 $\mu_\tau$，其空间边际为 $m\,dy$。在初时，$X_j$ 可平移到一致有界的集合且变差不超过 $\ell_j(0)$，故初始极限为图，$Z_0$ 为 BV 函数，$\operatorname{Var}(Z_0)\le l_0$。对时钟中其余时刻，尚不假设 $\mu_\tau$ 是图。

令 $v_j=-q_j$，取弱星极限 $v$，再对带位置标记的损失取弱极限 $\widetilde\nu$，投影为 $\nu$。在弱方程中可以通过 $v_j\mu_j\to v\mu$。先在 $y$ 光滑化 $v_j$，因其变差有界且 $\mu_j$ 的空间边际有界，一致误差为 $O(\text{光滑半径})$。光滑化后可将卷积移至测度和测试函数一侧，所得函数一致收敛，足以与 $v_j$ 的弱星收敛配对。还得到 $m v_y=\widehat d\,dy-\nu_\tau$，$\nu_\tau$ 总量为 $\widehat d$。


## 4　恢复平面向量与运动方程

### 4.1　每一列损失有界的切片

在 $d_j\le D_0$ 的切片上，$W_j$ 有统一上界且关于 $y$ 渐近等度连续。后者用高频相位稿第 4 节引用的短弧论证。只在 $S_j\ge\lambda$ 上控制弧长，长度可估为 $C_\lambda(|I|_y+\epsilon_j)$。取子列得一致极限 $W$。由 (5)
$$
                |\{S\le\lambda\}|_x\le C\lambda^{\beta/2}
                         \quad (0<\lambda<1/2),                       \tag{7}
$$
因为可在近似列上改用 $2\lambda$，$\epsilon_j^2\ell_j\to0$。特别地 $\{S=0\}$ 零测。

在 $S>0$ 的每个紧子弧上，$X_j$ 的增量一致收敛，极限导数为 $\xi/S$，导数对 $x=m y$ 取。可直接积分 $T=eW/S^2-pJ_{\rm rot}W/S^2$，在第二项用 $p=\epsilon Du$，$J_{\rm rot}$ 表示平面逆时针直角旋转。既然 $Z_j$ 有界，用可数多个子弧穷尽得到几乎处处及 $L^1$ 收敛。极限 $Z$ 在这些开弧上可取连续代表，并有
$$
                     Z_x=J'(X)\xi/S .                                \tag{8}
$$
右边只需 $Z=J(X)$，不必指定整条曲线的提升。由此切片的极限测度为图。即使不同子列产生不同的开弧分解，也能在两者交集几乎处处由 $Z$ 的导数恢复 $\xi/S$，因为 $J'(X)^*J'(X)$ 为恒等。故连续的 $W$ 唯一。在 $S$ 无零点时，对整圈用平面增量公式，得到 $\int\xi/S\,dx=0$。这种闭合来自原平面曲线，环面周期本身只能保证相差整数倍的周期。

$\alpha_j$ 的弱星收敛表明几乎处处在 $B$ 上至少存在一个有界损失子列，所以这些时刻有上述唯一的 $W,Z$。测度 $\mu_\tau$ 的位置一阶矩给出 $Z$，再在良好弧上用空间差分恢复 $W$，取连续代表。这也给出相应可测性。对任意固定 $\lambda>0$，在 $\alpha_j\ge\lambda$ 的下标上几乎处处在 $B$ 有 $W_j\to W$ 一致、$Z_j\to Z$ 于 $L^1$。若某一时刻只有有限个这样的下标，就忽略这一有限集。

### 4.2　标记测度先限制到非零应力

这里总的 $\Lambda_j=\alpha_jd\sigma d\tau$ 可能无界。只在标记空间 $S>0$ 的紧子集上取局部弱极限。带标记的 $f_j\Lambda_j$ 同时取极限。对任意 $\lambda>0$，
$$
 \begin{split}
  \alpha_j\int_{S_j\ge\lambda} d\sigma
       &\le C\lambda^{-2}\alpha_j^{1/2},\\
  \alpha_j\int_{S_j\ge\lambda}|f_j|d\sigma
       &\le C\lambda^{-1}\alpha_j^{1/4}.
 \end{split}                                                         \tag{9}
$$
由高频相位稿 (3) 和 $\alpha_j d_j$ 有界即得。故可以先只考虑 $\alpha_j$ 不太小的切片，以 (9) 舍去其余部分，并在 $B^c$ 上用 $\int_{B^c}\alpha_j\to0$。对留下的切片用 4.1 节的应力一致逼近，于是局部极限满足 $eT+pN=W$。如高频相位稿一样得 $\Lambda,F_*\Lambda$，$F_*^2\Lambda$ 的投影不超过 $\nu$。局部快导数测试与振子概率 $\pi$ 的辨认无需改动。$e\Lambda$ 在 $S>0$ 的投影仍为 $\alpha m\,dy\,d\tau$。事实上先乘应力的紧支撑截断，$e_jg_j=m_j-\epsilon_j^2g_j$，再用 $\epsilon_j^2\ell_j\to0$。

为辨认 $W$ 的导数，对每个在原点附近和无穷远处都为零的光滑向量函数 $\chi$ 使用
$$
           \partial_y(\alpha_j\chi(W_j))
                           =\alpha_j g_j \chi'(W_j) f_j N_j .
$$
上面的局部取极限合法。依次让 $\chi$ 等于恒等映射的紧圆环穷尽非零向量，就在 $S>0$ 上得到 $W_x=\langle N F_*\rangle_\pi/(\gamma S)$。从而与高频相位稿相同的正交投影给出 (2) 第一式。$W$ 只需在该开集上局部绝对连续。$A=\sqrt S W$ 在整圆上属于 $H^1$，且
$\int |A_x|^2\le(9/4)\int_{S>0}S|W_x|^2$。这由开集各分支上成立的导数估计和零点处连续取零得到，可逐分支积分再求和。

### 4.3　辨认速度和三次相关量

向量通量 $R_j$ 在趋近零应力处没有余项。取光滑 $0\le\psi\le1$，在 $[0,\lambda]$ 上为一，$[2\lambda,\infty)$ 上为零，$|s\psi'(s)|\le C$。由 $p=\epsilon Du$ 分部积分，
$$
 \int\psi(S)p^2d\sigma=
  \int\{\psi(S)(2e^2-\epsilon u f)-\epsilon\psi'(S)u p\,DS\}d\sigma .
$$
由 $|p|\le S,\ |DS|\le|f|$ 几乎处处，得到
$$
             \int_{S\le\lambda}S^2d\sigma
                              \le C(\lambda+\epsilon\sqrt d).
$$
故该处的 $\int|R_j|dy$ 受 $C(\sqrt\lambda+\sqrt{\epsilon_j})$ 控制。应力非常大则必有 $\alpha_j$ 小，用 (6) 即可。

三次相关量只在正物理时间内作测试，因 $t=0$ 的时钟部分几乎处处 $\alpha=0$。在高频相位稿第 5 节只取
$$
               h(u,\vartheta)=u^3\chi_R(u)h_0(\vartheta),
$$
其中 $\chi_R$ 为光滑紧支撑截断。该节式 (7) 仍成立。其左侧的时间分部积分用 $\epsilon\int |h|d\sigma\le C_R\epsilon M$，切向输运中的 $q_jh$ 也用此界。原有误差 $\epsilon\alpha_j\int |f|d\sigma$ 由 $\epsilon\sqrt{\alpha_j\ell_j}\le C\sqrt\epsilon$ 控制。该节估计 $\int_{|u|\le R}p^2$ 时，原函数选 $J(0)=0$，于是 $|J(u)|\le C_R\min(1,|u|)$，仍得 $C_R(\sqrt H+\epsilon\sqrt d)$。又
$$
         |L_h|\le C_R(p^2+u^4)\mathbf1_{\{|u|\le C_R\}} .
$$
在小应力处 $|L_h|\le C_R S^2$，故不会留下未记入的力项。大应力处 $p^4$ 的界完全保留，$u^8$ 这一项用截断后的 $u^8\le C_R u^2$。特别要检查该节排除尖峰的反证。若一段 $\sigma$ 长度趋零的弧承载固定量的弯曲能，则 $Z_j$ 在一个固定正长的 $y$ 子区间上振幅趋零。取子列得到该处的弱极限测度集中于常位置。由该时刻另一有界损失子列的 (8) 得到矛盾。这不要求对坏子列预先有位置强收敛。故三次测试的极限与该节完全相同。

这样 $R_j$ 的极限为 $R=-3\alpha\gamma S W_x$ 在 $B,\ S>0$ 上的零延拓。带位置标记时也有
$$
        J'(X_j)R_j\,dy\,\delta_{Z_j}d\tau
                  \ \longrightarrow\
                      J'(X)R\,dy\,\delta_Z d\tau .                    \tag{10}
$$
为详细说明这点，先舍去 $\alpha_j$ 很小的切片及 $S_j$ 很小的区域，使用上面的界。余下部分的 $y$ 小区间 $I$ 上有
$\int_I |R_j|dy\le C_\lambda\sqrt{|I|+\epsilon_j}$，由高频相位稿引用的局部分部积分估计得出，积分 $gp^2$ 的端点和 $\int g e^2$ 有界即可。也可直接用该估计对整条有界损失切片。$Z_j$ 在应力截断的正支撑上局部一致逼近 $Z$，因为这一带的 $X_j$ 增量有统一的渐近连续模。具体先乘一个在 $S$ 很小时为零的连续截断，$W_j$ 的一致收敛使替换截断的误差趋零。极限位置测试乘截断后是可测的 $C_y$ 值函数，可在 $L^1_\tau C_y$ 中逼近。由 (6) 可通过配对。最后依次撤去两个截断即得 (10)。从 (2) 第一式以及 $\alpha\sup S\le C$ 可知 $R$ 关于 $dx\,d\tau$ 平方可积，且空间平方积分在时钟上一致有界。


## 5　没有空间 BV 界时的存活路径

由第 3 节和 (10)，
$$
       \partial_\tau\mu+\partial_y(v\mu)+
                 \operatorname{div}_z(\mathcal R\mu)=-\widetilde\nu,
            \qquad \mathcal R=J'(X)R\text{ 在 }B,\quad
                         \mathcal R=0\text{ 在 }B^c .                 \tag{11}
$$
$\mathcal R$ 只依赖 $y,\tau$，在 $B$ 上使用已恢复的图。说明如何从此式推出**每一时刻**的测度都是图，包括全部物理时间停滞的部分。

对任意终时 $b$，按[允许零点的相位稿第 3 节](ZeroStress.zh.md)的卷积与反向追踪，从 $b$ 追踪到零。该论证只要求质量的弱连续、速度平方可积、损失非负，并未用到图性质。$z$ 变量换成四维，支撑仍在固定紧集。所有连续路径都可视为取值于该紧集，因为有理时刻的边际受控。$y$ 的投影是同样的保序收缩。给定终点参数，除零测集之外，在任一固定较早的时刻都有唯一的起点参数，因为一次非降满射的常值区间至多可数。对有理时刻同时使用这个结论，再用路径连续性，故几乎每个终点参数决定整条 $y$ 路径。初始图给出唯一初始 $z$，而
$$
                   z(b)=z(0)+\int_0^b\mathcal R(y(\tau),\tau)d\tau
$$
只依赖于它和这条 $y$ 路径。可按终点参数作条件分解，两个条件独立的路径几乎必然给出相同的终点位置。因此 $\mu_b$ 是图。$b$ 任意，结论得证。

此时 $Z_\tau$ 关于时间强连续于 $L^1_y$。确实，图测度的弱收敛给出 $Z_\tau$ 的弱 $L^2$ 连续性，而 $|Z_\tau|^2=2$。对任意 Lipschitz 的 $p$，将 $\int p\,dZ$ 定义为 $-\int p' Z\,dx$，不要求分布导数为测度。存活路径的换元原封不动给出相位稿式 (9)。所需的仅是 $Z$ 有界和插值的绝对连续路径。路径的值在各定时时刻按边际读出。

## 6　对有界但不一定 BV 的位置做方向测试

用[方向测试稿](DirectionalTests.zh.md)和[高频相位稿第 6 节](HighFrequency.zh.md)的有限尺度泛函，位置为 $Z$。将方向换成单位三维球面 $\mathbb S^3\subset\mathbb R^4$ 上的均匀测度 $d\omega(e)$，归一到 $\int|e\cdot v|d\omega(e)=1$ 对每个单位 $v$ 成立。角度积分和 $1/4$ 合并替换成这个测度。取
$$
              \eta=h^{10/\beta}
$$
作为 $\Psi$ 的中央正则化尺度。固定 $h$ 时，内层测试有共同的 Lipschitz 界。对一致收敛的测试，导数弱星收敛，故用 $-\int p' Z$ 的配对在 $Z$ 强收敛于 $L^1$ 时连续。由此极值、可测选择、时间连续性以及[收缩引理](Compression.zh.md)都适用。整个论证不需要所有切片有 BV 界。

在良好切片上定义 $\tilde\xi=J'(X)\xi$，$\tilde W=S\tilde\xi$，$\tilde A=\sqrt S\tilde W$，在零集上将后两者置零。则 $Z_x=\tilde\xi/S$ 在开集上成立，$\tilde A$ 全局连续且
$$
 \widetilde{\mathcal D}=\int_{S>0} S|\tilde W_x|^2dx
     \le\int_{S>0} S|W_x|^2dx+\int S\,dx,\qquad
          \int|\tilde A_x|^2\le\tfrac94\widetilde{\mathcal D}.          \tag{12}
$$
确实，$J''(X)[\xi,\xi]$ 是环面法向且范数至多一，$\tilde W_x=J'(X)W_x+J''(X)[\xi,\xi]$。第二式跨过零集可如第 4.2 节逐分支证明。由此 $\alpha\widetilde{\mathcal D}$ 一致有界。

核对方向测试稿中三处变化。

1. 在空间引理的上界和下界构造中，测试 $p$ 都在 $\{S=0\}$ 上取零。上界用 $l_*$，下界用 $a_*$，保证 $|p|/S$ 有界。逐个分支作分部积分，端点处 $pZ$ 趋零，两个积分绝对可和，因 $Z$ 有界，$p$ 为 Lipschitz，且 $\int |p|/S<\infty$。故这些测试仍只测到 (8) 的密度。若 $S$ 无零点，直接在整圆分部积分即可。对任意其他极大点只在 $S>0$ 的小区间作修改时也无问题。
2. 所有用 $\eta\int 1/S$ 估计小集合的地方，改用 (7) 的 $C\eta^{\beta/2}=C h^5$。控制导数的地方即使再除以 $h^2$，误差也只有 $O(h^3)$。空间极小值、障碍项和饱和区的证明不变。
3. 均匀方向下 $|e\cdot\tilde\xi|\le b$ 所占测度至多 $C b$。在一个区间上，投影符号改变的次数关于方向的积分至多为 $C\int |\tilde\xi_x|$。确实，两个单位向量的投影异号的概率等于夹角除以 $\pi$，由它们的二维平面内的旋转对称性可见。在越来越密的嵌套有限格点上计符号改变，积分后上界就是该总变差乘常数，再用单调收敛。几乎每个方向的投影零集长度为零，且在所有格点非零。由连续性，格点检测到所有真正的符号改变。方向测试稿式 (7) 在不变号、几乎处处非零的区间上也适用，因为在其中任何开区间都能得到严格改善。故该稿式 (8)、(9) 用符号改变次数即可，接触零点无需另计。

所以原证明给出 $\int S|P'|^2\le C_\theta(\widetilde{\mathcal D}+h^3)$，且 $P$ 收敛到 $l_\circ\tilde\xi$，其中此处以 $l_\circ=\min(\Lambda,G'(1/S))$ 表示理想的乘子，以免与初始长度混淆。强 $L^1$ 收敛与加权弱导数配对照旧成立。特别是
$$
  \lim_{h\to0}\int P'\cdot\mathcal R\,dx
     =\int_{S>0}(l_\circ\tilde\xi)'\cdot J'(X)R\,dx
     =\int_{S>0}(l_\circ\xi)'\cdot R\,dx .                      \tag{13}
$$
最后一式恰因二阶导数的法向分量正交。故环面的曲率没有在时间不等式里加入误差。

## 7　端点与结论

固定两个良好端点或把起点取为零。按相位稿第 4 节作时间比较。固定尺度先用 (11) 的路径恒等式，再用 (12) 和 (13) 在几乎处处的良好切片上去掉尺度。反向 Fatou 引理所需的统一上界由 $\alpha\widetilde{\mathcal D}\le C$ 及 $\int|\mathcal R|^2/S\le C\alpha\widehat d$ 给出。$\alpha=0$ 处用 $\mathcal R=0$。良好端点的数值极限由空间引理直接给出，初始端由 BV 版本的数值极限给出，**不需要**识别其他时钟切片上的数值极限。去掉惩罚和乘子上限，径向和角向符号由高频相位稿第 7 节保证，故对每个正截断有
$$
             \left[\int G(|Z_x|)dx\right]_{a}^{b}\le0 .
$$
初始时的 $Z_x$ 取 BV 导数的密度。对可数个趋零的截断同时使用单调收敛。初始值由 Cauchy 不等式至多为 $\sqrt{l_0m_0}$，良好端点由 (8) 得到要证的相位。这就证明了 (2)。

这个证明允许曲线在拐点附近丢掉频率，也允许一段曲线向无穷远跑去。它对初值需要 (1)。下一篇将 (2) 改写成只涉及实际流的[弯曲能估计](Bending.zh.md)。
