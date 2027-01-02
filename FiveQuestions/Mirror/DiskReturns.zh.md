# 在整个椭圆圆盘上统一记录两种转角

[长周期反射与精确张数](LongReturns.zh.md)将条件放宽到 $\epsilon\log(2n)$ 充分小。它用[非负系数与实投影](LongHarmonic.zh.md)和[圆心处的直角坐标](Cartesian.zh.md)统一控制所有正半径。整数 $j=qn-2N$ 同时决定[整张图趋于椭圆还是圆环](ShiftGeometry.zh.md)。

[二次范围的定理](Quadratic.zh.md)借助[反演和正系数估计](Coefficients.zh.md)将非圆紧区间的条件放宽到 $m\ge C n^2$，三图形计数相应放宽到 $M\ge C N^2$。

[原有的全周期界](../Catalogue/Envelope.zh.md) · [共振系数](Resonance.zh.md) · [高应力下的计数](ThreeFamilies.zh.md)

这里考虑 $\min |S|\ge d A^2,\ A^2=\max |S|\to\infty$，$0<d<1$ 固定，生成元 $a+ib$ 满足 $a^2+b^2=1,\ a>0$。用转数为正的方向。将周期理解为最短支撑周期，除非特别说明。令 $2m$ 是这个周期的拐点数，$\alpha$ 是实际转角，保留完整的实值。支撑返回可先不要求 $\alpha/(2\pi)$ 有理。

**定理 1。** 存在 $\lambda_d>0$。对 $m\le\exp(\lambda_d A^2)$ 的所有上述轨道，除每个快周期都重复的[短周期支](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/ShortPeriodClassification.md)以外，都有一个正整数 $n$，满足
$$
 \gcd(m,n)=1,\qquad m/n\asymp_d A^2,\qquad
 \left(\frac mn\right)^2\left(\frac{\alpha}{n\pi}-1\right)
                 = f\left(\sqrt{\min|S|}/A\right)+O_d(A^{-2}).        \tag{1}
$$
$n$ 是把短周期支移到圆心后的椭圆参数绕圆心的圈数。轴比可以任意接近 $1$。函数 $f$ 见[反射稿第 6 节](README.zh.md)，它在 $(0,1]$ 有一个单零点 $t_*$，一个非退化极小点，且 $f(1)<0$。当 $\alpha$ 很大时，$n$ 未必是最接近 $\alpha/\pi$ 的整数。

**定理 2。** 反过来，取互素的 $m,n$，令 $m/n$ 充分大，$m\le\exp(\lambda m/n)$，其中 $\lambda>0$ 充分小。以修正偏心率 $r$ 和初相位 $x$ 标记周期支撑。可在任意固定的 $0\le r\le r_+<1$ 及稍大范围中作此构造。$r>0$ 时，支撑返回只剩**一个实解析方程**，其左边对 $x$ 是奇函数，周期 $2\pi/m$。两个 $x$ 值 $0,\pi/m$ 总给出两条不同的反射对称支，且穷尽有镜面的解。$r=0$ 只用作解析延拓的端点。

转角在这整张参数表上都有解析表达。把 (1) 右端的主项写成
$$
  F(r)=\frac{3\pi}{32\gamma}(1+u)(-D_0+B_0u),\qquad
               u=\frac{r^2}{1-r^2},\qquad t(r)=\sqrt{\frac{1-r}{1+r}} .
                                                                         \tag{2}
$$
即 $F(r)=f(t(r))$。则 (1) 左端与 $F(r)$ 之差在任何固定阶导数意义下都是 $O(n/m)$，对所有 $x$ 一致。特别地每个给定 $x$ 及每个给定实转角至多有两个正 $r$。对给定的有理闭合角，每个 $m,n$ 所有图形的局部自由参数至多一个。若 $\alpha/(2\pi)=p/q$ 既约，则闭合图形的转数、拐点数分别是 $p,2mq$。未在这里断言任意长周期的奇函数没有额外的零点。

下面先对圆盘上的快周期映射进行解析平均，再解周期方程。证明分开处理两个容易混淆的量。椭圆本身的圆盘角沿每个慢半周旋转一圈，而平面切线在同一段上大约旋转半圈。

## 1　圆盘与平面角

设 $\epsilon=R^{-2}$，$R$ 与 $A$ 同阶。先取 $R=A$。沿用[椭圆稿](../Catalogue/Envelope.zh.md)的记号
$$
 \Pi=\sqrt{|S|}\,(S/|S|)/R,\qquad Z=X/(R\sqrt c),\qquad
 E=|\Pi|^2+|Z|^2,\quad j=\det(Z,\Pi)>0 .
$$
由同稿第 2 节，$j$ 有固定正下界。定义
$$
  z_0=\frac{|\Pi|^2-|Z|^2+2i\,Z\cdot\Pi}{E},\quad
  z=z_0\exp(i\operatorname{Im}z_0),\quad
  \varphi=\arg(\Pi+i Z)+\tfrac12\operatorname{Im}z_0 .
$$
此处 $i$ 表示复平面内的直角旋转。$|z|^2=1-4j^2/E^2$。圆盘原点没有坐标奇性，因为 $z_0\mapsto z$ 的导数在零点为恒等且在同心圆上严格保向。还有
$$
    \mathcal A=c(\Pi^2+Z^2)=cE e^{2i\varphi}\overline z.               \tag{3}
$$
$\varphi$ 与应力辐角只相差支撑变量的单值函数，因 $\operatorname{Re}((\Pi+i Z)\overline\Pi)>0$。应力与切线也有同一性质。因此支撑返回时 $\varphi$ 的增量就是 $\alpha$。

在快振子相位 $0\bmod P$ 上取一步，$P$ 为[单位振子](Passage.zh.md)的周期，$h=\epsilon\phi$。平均场在 $\sigma$ 时间中为 $\dot Z=\omega\Pi,\ \dot\Pi=-\omega Z,\ dh/d\sigma=|\Pi|^2$。直接微分得 $d z/dh=(4i\omega/E)z,\ d\varphi/dh=2\omega/E$。令
$$
 X_0(z,E,\varphi)=(iz,0,1/2),\qquad
 V=\Omega_0(E)X_0,\qquad \Omega_0(E)=4\omega P/E .
$$
则一次返回 $\mathcal T_b$ 在 $b=0$ 时为
$$
             \mathcal T_0=\mathrm{id}+\epsilon V+O(\epsilon^2).
$$
它与平面旋转交换，增量与 $\varphi$ 无关。由[一次返回的反演](Passage.zh.md)，
$C\mathcal T_b C=\mathcal T_{-b}^{-1}$，其中 $C(z,E,\varphi)=(\bar z,E,-\varphi)$。由[椭圆稿第 3 节](../Catalogue/Envelope.zh.md)，在略大的闭圆盘和能量紧区间中
$$
          |\partial_b\mathcal T_b|\le C_1\epsilon,\qquad
          \partial_b(\mathcal T_b)_E\le -c_1\epsilon .                \tag{4}
$$
一次返回的所有估计可在固定复邻域取导数。这里和下文复化都指将实坐标作为独立复变量。所有映射的角度增量取小提升。

## 2　可逆性使平均后的两种振幅都不动

在较小的固定复域中，存在离恒等 $O(\epsilon)$ 的实解析换坐标，保持反演并与平面旋转交换，使 $b=0$ 时的一步为
$$
 \begin{split}
   \mathcal T_0&=\mathcal N+\mathcal R,\qquad
           \|\mathcal R\|\le C_2 e^{-c_2/\epsilon},\\
   \mathcal N(z,E,\varphi)&=(e^{i\Omega}z,E,\varphi+\Phi),\\
   \Omega&=\epsilon\Omega_0(E)+O(\epsilon^2),\qquad
   \Phi=\epsilon\Omega_0(E)/2+O(\epsilon^2).
 \end{split}                                                          \tag{5}
$$
这里 $\Omega,\Phi$ 只依赖 $E,|z|^2$。以下给出含圆心的一致证明，避免在很小的椭圆参数上使用极坐标的导数界。

令 $L_\theta$ 为 $X_0$ 的流。对不依赖 $\varphi$ 的向量场，$L_\theta^*$ 是 $2\pi$ 周期的等距群作用，因角度增加的常数不参与导数。可以取圆盘和能量区间的复管状邻域，保留一系列递减的厚度，实旋转和 $C$ 保持每个复域。角度只记录增量，不限制基点。用 $\langle\ \rangle$ 表示群平均。对零平均场 $Y$，方程 $[V,U]=Y$ 有同域有界的零平均解，括号取 $DU V-DV U$。确实，
$$
       [V,U]=\Omega_0[X_0,U]-\Omega_0' U_E X_0 .
$$
先对 $E$ 分量求解，再对其余分量求解。$[X_0,\cdot]$ 在零平均部分的右逆就是将 $L_\theta^*$ 乘 $(\theta-\pi)/(2\pi)$ 后从 $0$ 积到 $2\pi$，分部积分即得。故 $\|U\|+\|DU V\|\le C\|Y\|$。若 $C^*Y=-Y$，则解可取 $C^*U=U$。

设当前 $\mathcal T_0=\mathcal N+\epsilon W$，$\|W\|\le w\le C_0\epsilon$，$\mathcal N$ 已为 (5) 中的形式，初始可取 $\mathcal N=\exp(\epsilon V)$。设损失的复域厚度为 $h\ge K\epsilon$，$K$ 充分大。本节的 $h$ 只表厚度。下述各次估计可按固定份数分配这次损失。由两映射的可逆性，
$$
              \|C^*W+W\|\le C\epsilon w/h .
$$
把 $\mathcal T_0(C\mathcal T_0 C)=\mathrm{id}$ 与 $\mathcal N(C\mathcal N C)=\mathrm{id}$ 相减即可。$\mathcal N-\mathrm{id}=O(\epsilon)$，导数的误差由 Cauchy 估计控制，$W$ 的自变量移动 $O(\epsilon)$，都给出所写界。

写 $W^-=(W-C^*W)/2$，取 $Y=W^--\langle W^-\rangle$，解上面的方程。平均 $\langle W^-\rangle$ 有形式 $(i a(E,|z|^2)z,0,b_0(E,|z|^2))$。旋转等变性给出径向与角向两个可能分量，反演去掉径向和能量分量。标量函数在原点解析，由 $z,\bar z$ 展开可见。在稍大圆盘中控制场就能控制 $a$ 在原点附近的模，在原点外可直接按非零坐标相除。因而两者的界为 $O(w)$，所需常数在递减域上统一。

令 $H=\mathrm{id}+U$，将 $\mathcal N$ 的两个角分别增加 $\epsilon a,\epsilon b_0$，得 $\mathcal N_+$。则
$$
             \|H^{-1}\mathcal T_0H-\mathcal N_+\|
                         \le C\epsilon w\,(\epsilon+w)/h .             \tag{6}
$$
为核对只损失一次 $1/h$，比较 $\mathcal T_0 H$ 和 $H\mathcal N_+$。前者是
$\mathcal N+U+\epsilon DV U+\epsilon W$ 加所写误差。后者是
$\mathcal N+\epsilon\langle W^-\rangle+U+\epsilon DU V$ 加同样误差。其中
$$
     U\circ\mathcal N_+-U=\epsilon DU V+O(\epsilon^2 w/h)
$$
沿连接两点的直线段积分即可。在线段上把位移换成该点的 $\epsilon V$，误差 $O(\epsilon^2)$ 乘 $\|DU\|\le C w/h$，主项用整个 $DU V$ 的界 $O(w)$ 再作一次 Cauchy 估计。无须控制 $D^2U$ 单独作用在两个 $V$ 上。相减后主项由括号方程消失。$H$ 的逆在缩小域存在且导数有界，因为 $\|DU\|<1/2$ 且位移小于预留厚度。

始终取 $h=K\epsilon$，使 (6) 每次把 $w$ 减半。$\sum w=O(\epsilon)$ 保证坐标总变化 $O(\epsilon)$，两个角的总修正 $O(\epsilon^2)$，因此迭代中对 $\mathcal N$ 的假设保持。可取至少 $c/\epsilon$ 步，另留固定厚度给最后的导数估计。所得就是 (5)。换坐标与 $b$ 无关，故 (4) 保持。这个论证只给指数小余项，没有假定映射精确可积。

## 3　计算两个角的差

令 $r=|z|$，$t=t(r)$，$B^2=E/(1+t^2)$。有
$$
 \Phi-\frac{\Omega}{2}=
     \frac{\epsilon^3 P}{2E\sqrt c\,B^4t^2}
         \mathscr Q\left(\frac{cr^2}{1-r^2}\right)+O(\epsilon^4),
 \qquad
 \mathscr Q(cu)=-D_0+B_0u .                                         \tag{7}
$$
包括 $r=0$，误差可在 $E,r$ 中求任意固定阶导数。

用[轴角计算 (5) 至 (9)](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/SelectedEccentricity.md)的 $\mathcal C=\mathcal A+O(\epsilon)$。在 $b=0$ 的一个快周期上，它的变化为 $\epsilon^3 P D+O(\epsilon^4)$，其中 $D$ 是该文 (5) 的右端除去 $\epsilon^2$ 并先除以 $w=|\Pi|^2$ 再取快相位平均。因为 $d\sigma/d\phi=\epsilon/w+O(\epsilon^2)$，而一个快周期内慢变量只变化 $O(\epsilon)$。沿 $L_\theta$ 取平均就是沿 $h$ 对平均半周取平均，用该文 (9) 除以半周的 $h$ 长度 $\pi E/(2\omega)$ 得
$$
        \langle D\rangle
           =\frac{i\mathscr Q(c r^2/(1-r^2))}
                        {E\sqrt c\,B^4t^2}\mathcal A .
$$
此处取标量平均。所有带平面转动权二的标量在 $L_{2\pi}$ 下不变。换坐标后，变化式右边只改变 $O(\epsilon^4)$，此处 $\mathcal A$ 在主项中使用新坐标的 (3)。平均后的 $\mathcal C$ 是
$e^{2i\varphi}\bar z(cE+O(\epsilon))$，由对角旋转不变性及平面转动权二得到。将 (5) 代入再取平均，左端即为这个平均值乘 $e^{i(2\Phi-\Omega)}-1$，差一个指数小量。两边平均后的误差也都带准确因子 $e^{2i\varphi}\bar z$，除去后仍在固定小复域有界。因而可在圆心同时读出 (7)。$B^4t^2=E^2(1-r^2)/4$，右侧主系数确为 $r^2$ 的解析函数。

还需把圆心对准真正的短周期支。在 $b=0$ 的反演固定面上，令 $z$ 实，只解 $\operatorname{Im}z'=0$。其导数为 $\epsilon\Omega_0+O(\epsilon^2)$ 在圆心附近成立，原点的误差指数小。故有唯一的指数小解 $z=z_s(E)$。此时出入两点都在反演固定面，再走一步返回，得到这张小图上的递增对合，因而逐点不动。上述固定性只在商去 $\varphi$ 后理解。令 $z\leftarrow z-z_s(E)$，(5) 至 (7) 仍成立，使用原来的两角函数即可。此时 $b=0$ 的 $z,E$ 余项在 $z=0$ 准确消失。下文用 $\eta=\exp(-c_3/\epsilon)$ 表示包含所需有限次导数的余项上界，可减小 $c_3>0$。

## 4　即使椭圆极接近圆，也有一个确定的整数

沿周期轨道用下标 $i$ 标记截面。由[原项目的旋转率估计](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/ExponentialPitch.md)，可在 (4) 的邻域工作。令 $r_{\max}=\max_i|z_i|$。对整圈的 $E$ 增量求和，(4) 与余项在原点的消失给出
$$
   \epsilon |b|\le C\eta\, m^{-1}\sum_i|z_i|,\qquad
   \operatorname{osc}E+\operatorname{osc}|z|\le C m\eta\,r_{\max}.   \tag{8}
$$
第二式直接逐步相加。故 $m\le\exp(\lambda_d/\epsilon)$ 时，选 $\lambda_d$ 充分小，要么 $r_{\max}=0$ 且 $b=0$，要么每个 $|z_i|\ge r_{\max}/2$。前者正是短周期支。后者的一步提升为
$$
    x_{i+1}-x_i=\Omega(E_i,|z_i|^2)+O(\eta),\qquad
    \varphi_{i+1}-\varphi_i=\Phi(E_i,|z_i|^2)+O(\eta),
        \quad x_i=\arg z_i .
$$
因此 $x$ 前进整圈数 $n$ 为正，$2\pi n/m=\epsilon\,4\omega P/E_0+O(\epsilon^2)$。相减用 (7)，以 $m/n$ 表示 $\epsilon$ 的主项，得
$$
 \left(\frac mn\right)^2\left(\frac{\alpha}{n\pi}-1\right)
      = \frac{\pi^2 E_0^2}{16\omega^3 P^2\sqrt c\, B^4t^2}
               \mathscr Q(cu)+O(\epsilon)=F(r_{\max})+O(\epsilon).
                                                                        \tag{9}
$$
最后一步用 $P^2\gamma=8\pi,\ c=3\gamma,\ \omega^2=\gamma/3$。修正前后圆盘半径相差 $O(\epsilon)$。在任一平均半周内可读出局部椭圆的两个应力极值到 $O(\epsilon)$，即 $B^2,B^2 t^2$，见[椭圆稿第 2、4 节](../Catalogue/Envelope.zh.md)。故在 $R=A$ 时 $B^2=1+O(\epsilon),\ t^2=\min |S|/A^2+O(\epsilon)$。这证明了 (1) 中的转角公式。

## 5　周期方程的统一解法

下面同时证明互素性和反向构造。给定 $m,n$，改取 $\epsilon=n/(mP)$，令 $e_*=2\omega/\pi$，于是 $\epsilon\Omega_0(e_*)=2\pi n/m$。在上节给出的实际轨道上，新旧 $R$ 同阶。$n$ 不会因改用这个尺度而改变。以下是一个直接的核对。

在两种尺度的坐标中，修正前的 $z$ 完全相同，$E$ 相差固定正倍数。两套新坐标都只改动了 $O(\epsilon)$，且在 $b=0$ 准确把同一短周期支移到零。后一条也可由 $z'=z$ 的两个实方程看出。它们除以 $\epsilon$ 后在原点对 $z$ 的线性化为可逆的 $\Omega_0 J_0$，$J_0$ 为直角旋转，故短周期支唯一。两套新坐标的转换与 $b$ 无关，故 $z$ 的差在全域为 $O(\epsilon |z|)$。取两个辐角之差的近零分支，沿周期列只增加一个端点差。$n$ 相同，$E=e_*+O(\epsilon)$。

为在必要时比较图形，固定每个 $\epsilon$ 所用的一套变换。给定圆盘半径 $r>0$，令 $b=r\beta$，写
$$
 z_i=r(1+v_i)e^{i x_i},\qquad x_i=x+2\pi n i/m+\sigma_i,\qquad
 E_i=e+r u_i,\qquad
       \langle v\rangle=\langle \sigma\rangle=\langle u\rangle=0 .
$$
这里平均取 $m$ 个站点的算术平均。暂时允许每一步有相同的径向误差 $D$，输入和输出各承担一半。即以
$r(1+v_i-D/2)e^{ix_i}$ 为输入的圆盘坐标，以
$r(1+v_{i+1}+D/2)e^{ix_{i+1}}$ 为输出坐标，能量用 $E_i,E_{i+1}$，要求两者由真实映射联系。平面角逐步另计。由于 $z,E$ 在 $b=0,z=0$ 时分别保持零与原值，把圆盘方程及能量增量各除以 $r$ 后在 $r=0$ 仍解析。用局部极坐标读取输出的相对长度与角度，比较点在单位圆上，所以可在同一个小复域操作。精确方程具有下列形式，
$$
 \begin{split}
  v_{i+1}-v_i+D &= R^v_i,\\
  u_{i+1}-u_i &= R^u_i,\\
  \sigma_{i+1}-\sigma_i &=
     \Omega(E_i,r^2(1+v_i-D/2)^2)-2\pi n/m+R^x_i .                  \tag{10}
 \end{split}
$$
在 $D,v,\sigma,u,e-e_*,\beta$ 的固定小复域中，三个 $R$ 在 $\beta=0$ 是 $O(\eta)$，对 $\beta$ 的导数为 $O(\epsilon)$，且 $\partial_\beta R_i^u\le-c_1\epsilon$ 在实域成立。所有界允许固定次导数，系数与站点数无关。

**存在和唯一性。** 取基点 $u=v=\sigma=D=\beta=0,\ e=e_0(r)$，其中 $\Omega(e_0,r^2)=2\pi n/m$。$e_0=e_*+O(\epsilon)$ 在固定小复域解析。基点残差 $O(\eta)$。线性化中先忽略 $O(\eta)$ 的导数。能量行取平均解出 $\beta$，再解出零平均的 $u$。第一行取平均解出 $D$，再解出 $v$。第三行取平均解出 $e$，再解出 $\sigma$。这使用能量行的平均导数、$\Omega_E$ 的模都至少为常数乘 $\epsilon$，以及周期差分在零平均列上逆范数至多 $2m$，由逐项累加再减平均得到。复域可预先缩小使两个导数下界保持。以最大范数计算，逆范数、二阶导数以及逐步恢复其他坐标的代价均至多是 $m+\epsilon^{-1}$ 的固定次幂乘常数。

因此，进一步缩小指数常数 $\lambda$，线性化可逆。在 $(m+\epsilon^{-1})^{-C_4}$ 的小球上用基点线性逆作迭代，$C_4$ 取充分大使 Lipschitz 常数小于 $1/2$。球内有唯一解，各偏差为 $O((m+\epsilon^{-1})^{C_5}\eta)$。这些界由小复域传给参数导数。任一真实周期列也在此球内。由 (8)，$u,v,\beta$ 指数小，角度增量求平均得 $e-e_0$ 指数小，再累加得到 $\sigma$ 指数小。这里对指数小量只乘了固定次幂的 $m+\epsilon^{-1}$，故同一个充分小的 $\lambda$ 可用。

若 $g=\gcd(m,n)>1$，循环移标 $m/g$ 个站点使 $x$ 只增加 $2\pi$ 的整数倍。由唯一性，$D=0$ 的真实轨道已经在 $m/g$ 步返回。故最短支撑必有 $g=1$，反之互素也排除更短支撑。这证明定理 1。

## 6　角度与反演

互素时，循环移标使 $x$ 增加 $2\pi n/m$，所以 $D,\beta$ 及角度和在 $x$ 中都有周期 $2\pi/m$。反演使 $x,D,\beta$ 同时变号，保持 $e,r$。因为两端各分配了一半径向误差，这个变换精确保持方程。角度和是偶函数。于是
$$
                 D(-x,r)=-D(x,r),\qquad \beta(-x,r)=-\beta(x,r).
$$
$x=0,\pi/m$ 时 $D=\beta=0$，轨道反演后与自己只差循环移标，给出两张不同的镜面支撑。反过来若闭合曲线有镜面，须有 $b=0$，且反演为循环移标，要求 $-x=x\bmod 2\pi/m$。对未闭合的支撑，这一说法指支撑轨道自身的反演对称。

在 (10) 的解图上，即使 $D\ne0$，各站点都与固定半径的刚性转动相差指数小。轴角增量 $\Phi$ 可按真实的一步求和，加上指数小误差便得 $m\Phi(e_0,r^2)$。由 (7) 和 $\Omega(e_0,r^2)=2\pi n/m$，得 (9) 的带导数版本，主项用 $r$。在 $r=0$ 还需排除小的线性项使根数增加。为此在 $r=0$ 把 (10) 的求解单独看一次。此时它等价于真实映射关于 $z,b$ 的一次变分，系数取在 $z=b=0$，能量 $e$ 为常数。下面说明整张解图的角度和对 $r$ 的一次导数为零。

为简化这一步，可在第 3 节末把圆心的二阶 Taylor 展开先精确整理，随后才在这套坐标中使用第 4、5 节。所作改动全是指数小的，(4) 至 (9) 不变。具体过程如下。

1. 在 $b=0$ 的圆心线上，商映射的线性化为
   $(z,E)\mapsto(B_E z,E+l_E z)$，其中 $B_E$ 是二维实矩阵，$E$ 分量表示相对于基点的变化。$B_E$ 与 $R_{\Omega(E,0)}$ 相差指数小，$l_E$ 也是指数小。由反演，$\det B_E=1$ 且两对角元相同。一个与反射交换的近恒等对角变换就把 $B_E$ 化为转角 $\theta(E)=\Omega(E,0)+O(\eta/\epsilon)$ 的转动。将 $\Omega$ 的常数项换成这个角。用 $E\mapsto E+l_E(I-B_E)^{-1} z$ 去掉线性行，损失至多 $C/\epsilon$，该变换也保持反演。后一点由 $l_E C=-l_E B_E^{-1}$ 得到。两个变换均可随 $E$ 解析地作。
2. 在新坐标中，二次项写作 $(H_2,g_2)$，分别为圆盘和能量分量。二次改换坐标所需的方程为
   $P_2(B_E z)-B_E P_2(z)=H_2(z)$ 和
   $L_2(B_E z)-L_2(z)=g_2(z)$。二次多项式的角频率是 $0,\pm2$，第一式没有共振，第二式只有零频。反演给出 $g_2(CB_E z)=-g_2(z)$，故零频为零。其余分母的模至少为常数乘 $\epsilon$。取 $L_2$ 零平均，解唯一。反射共轭坐标变换也消去同一二次项，因为原映射可逆且线性转动可逆，由唯一性变换保持反演。二次项在 (5) 的主映射中不存在，故这里所作变换仍是指数小的。
3. 在这样取定的坐标中，$b=0$ 的能量及圆盘余项都从 $|z|^3$ 阶才开始（固定 $\epsilon$）。于是 (10) 在 $r=0$ 的解为 $\beta=D=u_i=v_i=\sigma_i=0,\ e=e_0(0)$。对 $r$ 求一次导数，右端的非齐次项为零，故所有未知量的一次导数也是零。平面角的增量可能有关于 $z$ 的一次项，但沿 $m$ 个站点之和为零，因为 $\sum_{i=0}^{m-1}e^{2\pi i n i/m}=0$。这就给出角度和在零半径的一次导数为零。

式 (2) 的 $F''(0)<0$，其余正半径上恰有一个临界点，为非退化极小点。故在圆心的一小段，精确角度函数对正半径严格递减。在其余部分用一、二阶导数收敛，最多只有一个临界点。因此每个给定实角至多有两个正半径。每个 $x$ 上有限个半径，解析集局部维数至多一，也可直接在非临界点解出半径，在极小点附近用二次 Weierstrass 预备定理。两条镜面支上的闭合角由有理数选出，故这两支不含连续的非平凡闭合族。

## 7　两点推论

**转数与支撑周期。** 若原始闭合转数为 $N$，支撑分母为 $q$，总拐点数为 $2M=2qm$，则
$$
          2N-qn=\frac{(qn)^3}{M^2}\big(F(r)+O(n/m)\big).              \tag{11}
$$
因 $M/N\asymp A^2$，$N=o(A^4)$ 时右端趋于零，左端为整数。此时必有 $qn=2N$，而且 $r$ 趋于 (2) 的正零点。这里已排除短周期支。若 $N=O(A^4)$ 则左端保持有界，式 (11) 也给出允许的偏移整数和轴比的关系。特别地，此处的代数大小 $A^4$ 来自两个角的三阶差，并没有要求偏心率保持正下界。

**给定转角后的单变量检验。** 在远离圆心和极小值的区间，若固定的转角落在内侧并且离端点的余量大于关于 $m/n$ 指数小的相位变化，则可以对所有 $x$ 解得同一支 $r(x)$。$D(x,r(x))$ 是解析奇函数。若它不恒零，整个相位圆上只有有限个零点。若恒零，则得到一条真正变化的支撑族，两端经过镜面参数。给定的是有理闭合角时这就是闭合族。两端的闭合方程必有退化。这里的相位变化精确地由 (10) 解的偏差控制，为 $O(\exp(-c m/n))$，可减小 $c$。对于 $N=o(A^4)$ 的非短支，(11) 使半径恰在正零点附近，故上述单变量检验无须另加转角余量假设。[共振系数的估计](Resonance.zh.md)在 $m\ge C n^3$ 的范围内排除恒零，并把精确根数降到两个。

以上估计容许指数长的一段周期，却没有控制[非零旋转率构造](Rotating.zh.md)所用的任意长等待，更没有把一个指数小余项当作准确的零。
