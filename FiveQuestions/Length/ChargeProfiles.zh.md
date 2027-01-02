# 闭合自相似解的求和公式和对数增长解的同一系数

[应力积分与一般长度判据](Charge.zh.md) · [任意转数下的对数增长构造](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/Research/AllTurnLimits/README.zh.md)

沿用前篇
$$
 p=k_s,\quad e=k^2/2,\quad R=\sqrt{e^2+p^2},\quad
 F=k_{ss}+k^3/2,\qquad Q=p^2 F^2+kpF F_s-e F F_{ss}.
$$
令 $P$ 是振子 $u''=-u^3/2,\ u(0)=0,\ u'(0)=1$ 的周期，$\gamma$ 是其 $u^2/2$ 的周期平均。这两个数也出现在[高应力闭合方程](../Mirror/Passage.zh.md)中。

**闭合求和公式。** 设平面自相似解在所考察的尺度上以 $a>0$ 膨胀、以 $b$ 旋转，即
$$
           -F=(aX+b JX)\cdot N,\qquad J(x,y)=(-y,x).
$$
以 $Z$ 表示完整参数周期内 $k$ 的不同零点数，重零点各计一次，包括只相切而不换号的零点。则
$$
           \boxed{\displaystyle \int\frac{Q}{R^{5/2}}\,ds
                               =a\gamma P Z .}                       \tag{1}
$$
积分绝对收敛。按重复遍历计算时两边按同一倍数增加。特别地即使 $b\ne0$，公式也不需旋转率修正项。高应力图形每个零点都是简单的，故右侧就是 $2a\gamma P M$，其中 $2M$ 为整圈拐点数。

**有两个圆形末端的旋转解。** 对[以前用于构造对数增长解的完整剖面](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/Research/RotatingFront/LogarithmicGrowth.tex)，取原稿的归一化，旋转频率为 $\omega>0$，此处与椭圆平均频率无关。则
$$
             \int_{\mathbb R}\frac{Q}{R^{5/2}}\,ds
                        =\frac32\gamma P-2\sqrt2\,\omega .            \tag{2}
$$
右边第二项出自两个圆形末端。以前的闭合演化由两份剖面拼成。下面还证明，对每条这样的实际闭合流，[应力积分稿 (4)](Charge.zh.md)的左边为 $O(1)$。这是比该稿为对数上界所要求的估计更强的界，尽管长度本身确实多出一个对数因子。

## 1　每个曲率零点的系数

以 $J_\mu$ 为前篇 (2) 中的积分。对一条固定的非直线解析闭曲线，
$$
 \begin{split}
 J_\mu&=\frac{\gamma P}{2}Z\log(1/\mu)+O(1),\\
             \mu\partial_\mu J_\mu&\longrightarrow-\frac{\gamma P}{2}Z
                         \qquad(\mu\downarrow0).                     \tag{3}
 \end{split}
$$
对有限弧同样成立，端点处的零点只计一半。由前篇 (9)，
$$
 b_\mu(k)=\frac I2\frac{e}{(e^2+\mu^4)^{3/4}},\qquad
   I=2\int_0^1\frac{v^2}{\sqrt{1-v^4}}\,dv=\frac{\gamma P}{2\sqrt2}.
$$
代换 $v=(1+y^2)^{-1/4}$ 和振子第一积分分别给出两式。于是
$$
       \int_0^h b_\mu(v)\,dv=\frac{\gamma P}{4}\log(1/\mu)+O_h(1)
                       \qquad(h>0\text{ 固定}).
$$
确实，$b_\mu(v)=\mu^{-1}b_1(v/\mu)$，且
$b_1(z)=\gamma P/(4z)+O(z^{-5})$ 在正无穷成立。对数导数为 $-h b_\mu(h)\to-\gamma P/4$。在每一段单调区间代入曲率端点。两端同号非零时两个对数抵消，过零时有两份贡献。若在极值处触零，则左右各有一份贡献。恒定曲率直接处理。

余项 $h_\mu^{\,0}$ 由 $\sqrt e$ 控制，$\mu$ 乘其导数由 $C\sqrt e$ 控制，且后者逐点趋零，由前篇 (9) 的积分公式及 $|\mu\partial_\mu g_\mu|\le5g_\mu$ 可知。故 (3) 成立。对 $\mu\ge1$，$J_\mu\le J_1$。概率平均 $\int\log(\mu/\lambda)\,d\nu_\lambda(\mu)=2$，因而 $\bar J_\lambda$ 有相同的对数首项。

## 2　相似运动与边界

写 $G=(aX+b JX)\cdot T$，则
$$
                F_s=k G-b,\qquad G_s=a-k F.                         \tag{4}
$$
自相似解解析，因其常微分方程解析。若 $k=p=0$，在 $F\ne0$ 时零点为二阶。在 $F=0$ 时必须有 $b\ne0$，否则由 (4) 得直线，故为三阶。只需在这两类点检验收敛。距零点的弧长记 $x$。二阶时 $R\asymp |x|,\ Q=O(x^2)$；三阶时 $R\asymp x^2,\ F=O(|x|),\ Q=O(x^6)$。故 $|Q|/R^{5/2}$ 局部可积，$F^2/\sqrt R$ 也可积。

位置放大 $h>0$ 时，$J_\mu(hX)=J_{h\mu}(X)$，旋转不改变积分。将[局部平衡 (6)](Charge.zh.md)用在随相似运动一起走的任一有限弧上，得到
$$
 a\mu\partial_\mu J_\mu
   =-\int(w_\mu F^2+g_\mu Q)\,ds+
        [ (h_\mu)_p(-F_{ss}-k^2 F)+a_\mu(R)(pF-k F_s)+G h_\mu]_-^+ .\tag{5}
$$
这里 $a$ 为膨胀系数，$a_\mu$ 为权函数。闭合时边界消失。$w_\mu\le R^{-1/2}$ 且 $R>0$ 时 $w_\mu\to0$，$g_\mu\le R^{-5/2}/2$。由支配收敛和 (3) 得 (1)。

开剖面上先取两端曲率均非零的有限截段，仍先令 $\mu\downarrow0$。在原稿记号下 $a=1/2,\ b=-\omega$。剖面 $k$ 及其固定阶导数指数趋于圆的数据，两端 $k\to\pm1,\ G\to\mp\omega$，故 (5) 中只剩 $G h_\mu$ 的边界极限，$h_0(\pm1,0)=1/\sqrt2$。此外 $Q$ 在两端指数衰减。再将两端推到无穷，由[剖面的三个简单零点](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/Research/ProfileZeros/README.zh.md)，得 (2)。不能在固定 $\mu>0$ 时先把 $J_\mu$ 积到无穷。

这里的边界项也可以反过来确定长度增长系数。由已知的拼接定理，
$$
 \lim_{t\to\infty}\frac{L(t)}{t^{1/4}\log t}
    =2^{5/4}\omega
    =2^{-1/4}\left(\frac32\gamma P
                      -\int_{\mathbb R}\frac{Q}{R^{5/2}}\,ds\right).   \tag{6}
$$
这个表达式只用开剖面的内在曲率数据，转数选择不改变它。

## 3　对数增长的实际轨道上没有累积的正向超额

在[任意转数的构造](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/Research/AllTurnEnergy/README.zh.md)中，取原有时间平移，写 $\rho=(C+2t)^{1/4},\ \tau=\log\rho$。令 $\ell=L/\rho,\ M=\rho E$，归一化弧长为 $x=s/\rho$，曲率为 $u=\rho k$，力为 $f=u_{xx}+u^3/2$，应力为 $r=\rho^2 R$。已知
$$
  \ell=8\omega\tau+O(1),\quad M=4\omega\tau+O(1),
                 \qquad M_\tau=M-2\int f^2 dx.                       \tag{7}
$$
原有[两臂的估计及反射](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/Research/RotatingFront/LogarithmicGrowth.tex)给出下列性质。选足够迟的固定起点，两份剖面的六个零点各有不交的小邻域，$|u_x|$ 在这些邻域上有统一正下界，每个邻域的左右两端曲率有异号的非零极限。其余位置 $|u|$ 有正下界。$u,u_x$ 有一致上界，因中心有剖面的 $C^1$ 收敛，外段截断误差与坐标修正指数小，演化误差的加权 $H^2$ 一致界给出 $C^1$ 界。更具体地，有取值为 $\pm1$ 的分段常值函数 $\varsigma$，切换次数有界，并且
$$
         \int(|u-\varsigma|+|u_x|)\,dx\le C_1,\qquad
                       0<c_1\le r\le C_2.                           \tag{8}
$$
这里 $\varsigma$ 只记各端所接圆的方向。由剖面指数尾部及全长度 $O(1+\tau)$ 乘以指数小误差得到积分界。有限的初端时间可以另外用光滑性及[六个简单零点](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/Research/SixAllTurns/README.zh.md)处理。

以下证明更精确的累计公式。令 $s_\lambda=\log(1/\lambda)$，$z=\lambda\rho$，固定 $0<z\le2$，令 $\lambda\downarrow0$，终时 $t$ 由 $\lambda\rho(t)=z$ 给出。则
$$
 -\int_0^t\!\!\int \bar g_\lambda(R) Q\,ds\,dt'
             =(4\sqrt2\,\omega-3\gamma P)s_\lambda+o(s_\lambda).     \tag{9}
$$
这里的 $t'$ 只表示积分时间。首项系数严格负，由 $0.115035<\omega<0.115036,\ \gamma>0.45,\ P^2\gamma=8\pi$ 即知。

### 切片项

在 $0<z\le2$ 一致地，
$$
       \bar J_\lambda(t)=
          3\gamma P\log_+(1/z)+\tfrac12\bar a_z(1/2)\ell+O(1).        \tag{10}
$$
先在归一化坐标中用 (9) 的分解（指[前篇 (9)](Charge.zh.md)）。在六个小区间上换元到曲率本身，按本篇第 1 节逐一算对数。端点曲率都与零保持距离，故常数统一。其余位置的密度是光滑函数，在 $|u|$ 有正下界的紧区间上关于 $u,u_x$ 的导数对正则尺度一致有界，故 (8) 把它们换为圆的密度只损失 $O(1)$。最后作概率平均。这证明 (10)，也说明不能在很早时刻丢掉 $\log_+(1/z)$。

### 耗散项

令 $K_\lambda(t)=\int_0^t\int \bar w_\lambda(R) F^2 ds\,dt'$。改用 $\sigma=\log\rho(t')$，
$$
      K_\lambda(t)=2\int_{\tau(0)}^\tau\!\!\int
                     \bar w_{\lambda e^\sigma}(r)f^2\,dx\,d\sigma .
$$
在任一晚时刻的固定长时间窗 $[\tau-h,\tau]$ 上，
$$
                  \int_{\tau-h}^\tau\int|f-\varsigma/2|^2
                                      \,dx\,d\sigma=O_h(1).          \tag{11}
$$
事实上 (7) 给 $\int\!\int f^2=\int\ell/4\,d\sigma+O_h(1)$。在每个时刻分段积分 $\varsigma u_{xx}$，由切换数及 $|u_x|$ 的界得到 $O(1)$。另一项 $\int\varsigma u^3/2=\ell/2+O(1)$ 由 (8) 得到。三项展开便是 (11)。

固定 $z>0$，由 (11) 和 Cauchy 不等式，最后 $h$ 个时间单位里把 $f^2$ 换成 $1/4$ 只损失 $O_{h,z}(\sqrt{1+\tau})$。再由 (8) 将权重的 $r$ 换成 $1/2$ 只损失 $O_{h,z}(1)$。对更早的部分，(8) 给 $\bar w_{\lambda e^\sigma}(r)\le C(\lambda e^\sigma)^{1/2}$，用 (7) 每单位时间积分得到
$$
              K_\lambda(t)\le C z^{1/2}(1+\tau)                     \tag{12}
$$
及早于 $\tau-h$ 的贡献至多 $C e^{-h/2} z^{1/2}(1+\tau)$。故先令 $\lambda\downarrow0$，再令 $h\to\infty$，有
$$
 \frac{K_\lambda(t)}{s_\lambda}
       \longrightarrow 4\omega\int_0^z \bar w_y(1/2)\frac{dy}y
                      =4\omega(\sqrt2-\bar a_z(1/2)).               \tag{13}
$$
最后一步用 $-\mu\partial_\mu a_\mu(r)=w_\mu(r)$，且平均的概率在 $\mu/y$ 上固定。上述收敛在 $z$ 的任意紧正区间内一致，或用左边关于 $z$ 单调及极限连续推出。

### 时间上确界

由前篇 (7)，(9) 左边恰为
$\bar J_\lambda(t)+K_\lambda(t)-\bar J_\lambda(0)$。用 (3)、(10)、(13) 得到 (9)。在任意固定 $\delta\le z\le2$ 上，表达式最终为负。在 $0<z<\delta<1$ 时，(10)、(12)、$\bar a_z(1/2)\le\sqrt2$ 给
$$
 \bar J_\lambda(t)+K_\lambda(t)-\bar J_\lambda(0)
      \le (4\sqrt2\,\omega-3\gamma P+C\sqrt\delta)\tau+O(1).
$$
先固定充分小的 $\delta$ 即得统一上界。整个 $0\le t\le\lambda^{-4}$ 在小 $\lambda$ 时均有 $z\le2$。因此
$$
                \boxed{\mathcal U_\lambda(\lambda^{-4})=O(1).}       \tag{14}
$$
这说明[一般估计 (3)](Charge.zh.md)中的初值对数项本身已不可去掉。即使在有符号积分的上确界一直有界的情形，整条曲线的归一化长度也能按对数发散。对任意一般流，(9) 和 (14) 并无已知保证。
