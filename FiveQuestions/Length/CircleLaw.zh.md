# 长度增长从哪里来

[由闭合流提取开曲线](Fronts.zh.md) · [零点等价定理](Defect.zh.md) · [应力求和](ChargeProfiles.zh.md) · [任意转数的达到例](https://github.com/qumiha151-wq/lemniscate-stability-lean/tree/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/Research/AllTurnLimits)

沿用[上篇](Defect.zh.md)的记号
$$
  \rho=(1+2t)^{1/4},\quad \tau=\log\rho,\quad Y=X/\rho,\quad
  q=L/\rho,\quad u=\rho k,\quad f=2u_{xx}+u^3,\quad v=uf-1 ,
$$
$x$ 为 $Y$ 的弧长，$T$ 为正向单位切向，$N=iT$。膨胀中心的选择可以作一次任意固定平移。$f$ 是[应力求和](ChargeProfiles.zh.md)末节归一化力的**两倍**。

## 定理

假设同一条闭合流满足上篇五个等价条件中的任一项，例如每圈曲率零点数有界。则对所有充分晚的时间及每个 $j\ge1$，
$$
 \begin{split}
 \int\left(\big||u|-1\big|+|\partial_x^j u|+|Y+uN|\right)\,dx&\le C_j,\\
 \|Y\|_\infty+\|\partial_x^j u\|_\infty+\|u\|_\infty&\le C_j,\\
              |q'|+|2\rho E-q|+\left|\sqrt{2LE}-q\right|&\le C .
 \end{split}                                                         \tag{1}
$$
这里 $E=\tfrac12\int k^2\,ds$。常数可依赖曲线，不依赖总长度。

对每个曲率零点 $z$，记
$$
 \varepsilon_z=\tfrac12\big(\operatorname{sgn}u(z+)-\operatorname{sgn}u(z-)\big),
 \qquad \Omega_z=-f_x(z),\qquad
        \mathcal R=-2\sum_z\varepsilon_z\Omega_z .
$$
$\Omega_z$ 是该点切线的角速度，按 $\tau$ 计。在零点处换参的切向速度不改变这个读数。对**任意两个晚期时刻** $a<b$，
$$
             \boxed{\quad q(b)-q(a)=\int_a^b\mathcal R(\tau)\,d\tau
                                      +O(1).\quad}                   \tag{2}
$$
误差界与这两个时间无关。因此长度有四次根上界当且仅当这个带符号积分有界。若 $\mathcal R$ 的长期平均存在且为 $c$，则
$$
        \lim_{t\to\infty}\frac{L(t)}{t^{1/4}\log t}
                         =2^{1/4}c/4 .
$$
反向也成立。以上极限也可同时改为上极限或同时改为下极限。

当 $q$ 无界，沿任何 $q\to\infty$ 的时间列，按弧长抽样的位置和有向切线满足
$$
 \boxed{\ 
 \frac1q\int \Psi(Y,T)\,dx =
 \frac1{4\pi}\sum_{\sigma=\pm1}\int_0^{2\pi}
               \Psi(e^{i\theta},\sigma i e^{i\theta})\,d\theta
       +O\left(\frac{\|\Psi\|_\infty+\operatorname{Lip}\Psi}{q}\right).
 \ }                                                                 \tag{3}
$$
这对任意有界 Lipschitz 函数成立。固定转数不影响极限中的一半对一半。该结论涉及按完整遍历的统计分布，仍允许有限段弧偏离单位圆。没有断言点集收敛到圆周。

## 1　从平方积分到各阶平方积分

上篇给出 $\int(|u|-1)^2\le C$ 以及所有固定阶导数的统一上界。写 $E_j=\int|\partial_x^j u|^2$，$j\ge1$。取在 $|u|\ge1/2$ 等于符号函数的有界光滑函数 $\sigma(u)$，则 $\|u-\sigma(u)\|_2\le C$，且 $|\{|u|\le1/2\}|\le C$。分部积分有
$$
      E_1=-\int(u-\sigma(u))u_{xx}+\int\sigma'(u)u_x^2
           \le C(1+\sqrt{E_2}).
$$
由分部积分或傅里叶插值，给定 $m\ge2$ 和 $\epsilon>0$ 时
$$
                  \sum_{1\le j<m} E_j\le\epsilon E_m+C_{\epsilon,m}.
$$
用上篇 (12) 或 $[\partial_\tau|_{\rm mat},\partial_x]=-v\partial_x$，导出
$$
              \dot E_j\le -4 E_{j+2}
                + C_j\sqrt{E_j}\left(1+\sum_{l=1}^{j+2}\sqrt{E_l}\right).
$$
事实上除主项 $-2\partial_x^{j+4}u$ 外，每一项都是有界系数乘至少一个一阶到 $j+2$ 阶的导数，弧长元的变化为 $v\,dx$。吸收后 $\dot E_j\le-E_j+C_j'$。因此每个 $E_j$ 都一致有界。特别地
$$
    \|v\|_2+\|z\|_2\le C,\qquad z=u^2-1,
$$
且 $v,z$ 的各阶导数的 $L^2$ 范数也有界。

## 2　如何在变长的圆上使用单位圆的谱隙

在材料点上有恒等式
$$
 \begin{split}
   \dot z&=\mathcal L z+P,\qquad
   \mathcal L=-2\partial_x^4-5\partial_x^2-4,\\
   P&=16u_xu_{xxx}+12u_{xx}^2+(10-12u^2)u_x^2
                        -10uz u_{xx}-2z^2(u^2+2).                     \tag{4}
 \end{split}
$$
所有非线性项都至少有两个平方可积的因子。因此 $P$ 及其各阶导数在 $L^1$ 和 $L^\infty$ 中一致有界。$\mathcal L$ 的负号傅里叶乘子
$$
              2\xi^4-5\xi^2+4=2(\xi^2-5/4)^2+7/8
$$
在连续频率上已有谱隙，与周期无关。

令 $K_b$ 为 $\mathcal L$ 的整线热核。有 $c>0$，使 $j=0,1,2,3$ 时
$$
     \int(1+|r|)|\partial_r^j K_b(r)|\,dr
             \le C(1+b^{-j/4})e^{-c b}\qquad (b>0).                  \tag{5}
$$
在 $b\le1$ 时令 $\xi=b^{-1/4}\zeta$，余下的傅里叶函数在 Schwartz 空间一致有界。在 $b\ge1$ 时，取出 $e^{-c b}$，其中 $0<c<7/8$，其余各固定阶 Schwartz 半范数仍一致有界。

为处理位置随材料点移动，先证一个换测度不等式。将任意材料点集合从 $s$ 跟踪至 $\tau=s+b$，记其弧长为 $m$。由 $|\dot m|\le\|v\|_2\sqrt m$ 得 $m(\tau)\le2m(s)+Cb^2$。对函数的超水平集积分，若 $g$ 在 $s$ 时刻给定，$y_s$ 是材料点 $y$ 在该时刻的弧长坐标，则
$$
         \int |g(y_s)|\,dx_\tau(y)
                 \le2\|g\|_{L^1(dx_s)}+C b^2\|g\|_\infty .           \tag{6}
$$
此处若仅用 $v$ 的上确界，会出现可能超过谱隙的指数。

对每个终点 $y$，在整个时间段以该材料轨道为弧长零点。按上篇 (12) 的推导，在此坐标 (4) 的右边还需加上
$$
   V_{s,y}(r) z_x(y_s+r,s),\qquad
   V_{s,y}(r)=-\int_0^r v(y_s+l,s)\,dl .
$$
在固定 $r$ 处，按 $y_s$ 积分，这个乘积的 $L^1$ 范数至多为
$|r|\|v\|_2\|z_x\|_2$，上确界至多为 $C|r|$。其 $r$ 的任意固定阶导数也有 $C_j(1+|r|)$ 的两项界。至少一次微分落到 $V_{s,y}$ 时，用 $v$ 的导数与 $z$ 的导数相乘。以上对跨越很多周期的 $r$ 仍成立。

在整线写 (4) 加漂移的 Duhamel 公式，取 $r=0$，再对终点 $y$ 积分。右端非齐次项在过去时间距 $b$ 的贡献由 (6)、(5) 至多为 $C(1+b^2)e^{-cb}$。固定起始时刻的齐次项也有相同估计，常数允许依赖起始的一圈积分。故 $\int|z|$ 一致有界。求 $j$ 阶导数时，最多把三阶留给核，余下的放到源项和初值上。多出的 $b^{-3/4}$ 在零附近可积，故
$$
                       \sup_\tau\|\partial_x^j z\|_1<\infty
                         \quad (j\ge0).                               \tag{7}
$$
所有整线公式都可先以有限时间段和空间截断得到，核的快速衰减允许至多线性增长的漂移。这里没有固定周期的假设。

在 $|u|\ge1/2$ 上从 $z=u^2-1$ 恢复 $u$ 的各阶正阶导数，用 (7) 和一致上界。在其余集合利用有界测度即可。又 $\big||u|-1\big|\le |z|$，从而 $v,f-u$ 以及它们各阶导数的 $L^1$ 也有统一界。尤其 $|q'|=|\int v|\le C$。由 $\int u^2=q+O(1)$ 得能量和乘积两式。

## 3　拐点读数

纯法向运动时 $\partial_\tau (u\,dx)=-f_{xx}\,dx$。由每个切片的零点集有限，可在固定材料圆上用支配收敛求 $\int |u|\,dx$ 的导数。得到
$$
     \frac{d}{d\tau}\int |u|\,dx
              =-\int\operatorname{sgn}(u) f_{xx}\,dx
              =2\sum_z\varepsilon_z f_x(z)=\mathcal R .
$$
不需对零点轨道求导，多重变号只贡献一次，同号相切没有贡献。左端为局部绝对连续函数的导数。由 (1) 可知 $\int|u|=q+O(1)$，对两端作差便得 (2)。

对任何闭合自相似解，沿同一个时刻所有零点都读出同一个角速度。因为切向角在零点处不受切向重参数化的影响，而膨胀不改变角度。这与[允许非零旋转率的无镜面解](../Mirror/Rotating.zh.md)也相容。闭合一圈 $\sum\varepsilon_z=0$，所以 $\mathcal R=0$。

对[原项目任意转数的解](https://github.com/qumiha151-wq/lemniscate-stability-lean/tree/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/Research/AllTurnLimits)，有两份过渡弧。按其中一份的方向，曲率从 $-1$ 到 $+1$，三个简单零点的 $\varepsilon_z$ 之和为一。其切线极限角速度为 $-2\omega$，由[剖面方程 (4)](ChargeProfiles.zh.md)的 $b=-\omega$ 和本篇力的二倍约定得到。反射一份两个符号都翻转。原构造在过渡弧上给出一阶收敛，上篇的高阶一致界通过插值给出计算 $f_x$ 所需的收敛。因此
$$
                  \mathcal R\to 8\omega,\qquad
          \lim\frac{L(t)}{t^{1/4}\log t}=2^{5/4}\omega .
$$
若选择相反的全局行走方向，计算给出同一值。这个推导只用过渡弧局部收敛和零点控制。

## 4　位置和方向同时取极限

沿材料点 $\dot Y=-Y-fN$，所以 $Y$ 一致有界。令 $C=Y+uN$，有
$$
                   \dot C=-C+(u-f+\dot u)N+u f_x T .
$$
右侧除 $-C$ 外各项的 $L^1,L^\infty$ 有界，因为 $\dot u=-f_{xx}-uv$，第 2 节已给出所需估计。用衰减核 $e^{-b}$ 积分，再用 (6)，得到 $\int|C|$ 一致有界。由此证明 (1) 全部结论。

现在按曲率符号 $\sigma$ 分成有界多段，每一段用 $-\sigma N$ 代替 $Y$，总位置误差不超过
$\int(|C|+\big||u|-1\big|)$。把积分元换为 $|u|\,dx$ 也只损失有界量。于是每段按切向角行走，位置为 $-\sigma N$，切向恰为位置乘 $\sigma i$。每段除完整的周数外剩余转角至多 $2\pi$。最后
$$
     \int_{\{\pm u>0\}}|u|\,dx
                   =\tfrac12\int |u|\,dx\ \pm\pi\,\operatorname{turn}(X)
                   = q/2+O(1) .
$$
两种方向对完整圆周的贡献便是 (3)。以连续函数在固定圆盘上的一致逼近也可得到相应的弱收敛。

**适用范围。** 这里处理了所有曲率零点数有界的流，包含仅由[时空平均](Defect.zh.md)推知这一性质的流。公式 (2) 的零点求和恒等式一般成立，但让它在任意两个时刻都以有界误差代替实际长度增量，本文用到了 (1)。若拐点数随时间无界，目前仍缺相应的普遍上界。
