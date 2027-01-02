# 在终时的尺度检验长度，拐点的系数恰为 π

[最佳大应力权重](Average.zh.md) · [一般局部平衡](Charge.zh.md) · [拐点及旋转剖面](ChargeProfiles.zh.md) · [原项目的任意转数例子](https://github.com/qumiha151-wq/lemniscate-stability-lean/tree/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth)

沿用 $e=k^2/2,\ p=k_s,\ R^2=e^2+p^2,\ F=k_{ss}+k^3/2$。设 $\lambda>0$，
$$
 \begin{split}
 G_\lambda(t)&=\int\frac{\lambda F^2}{\sqrt{\lambda^4+R^2}}\,ds,\\
 J_\lambda(t)&=\int_\lambda^\infty\int
                      \frac{e\sqrt{\mu^4+R^2}}{\mu^4+e^2}\,ds\,d\mu,\\
 g_\lambda(r)&=\int_\lambda^\infty(\mu^4+r^2)^{-3/2}\,d\mu,\qquad
 Q=p^2F^2+kpF F_s-eF F_{ss}.
 \end{split}                                                         \tag{1}
$$
本篇使用与[前篇](Charge.zh.md)不同的尺度权。$Q$ 完全相同。

## 1　任意光滑闭合流

对 $t_1-t_0\le\lambda^{-4}$，
$$
 \begin{split}
 \lambda\max_{[t_0,t_1]}L
        &\le C\left(\lambda L(t_0)+\int_{t_0}^{t_1}G_\lambda(t)\,dt\right),\\
 \int_{t_0}^{t_1}G_\lambda(t)\,dt
        &=J_\lambda(t_0)-J_\lambda(t_1)
                 -\int_{t_0}^{t_1}\!\!\int g_\lambda(R)Q\,ds\,dt .      \tag{2}
 \end{split}
$$
第一式就是[长度定理 (1)](Average.zh.md)，取 $r=1/\lambda$。第二式保留了时空正负抵消和全部终点差。即使 $k=p=0$，两式所用密度仍光滑。

**三个充分检验。** 令 $T$ 只取充分大的二的整数次幂。下列条件任意一项都给 $L(t)=O(t^{1/4}\log t)$。

1. $\int_T^{2T}G_{T^{-1/4}}(t)\,dt=O(\log T)$。若这一项有界，则长度为 $O(t^{1/4})$。
2. $\int_0^T G_{T^{-1/4}}(t)\,dt=O(\log T)$。
3. 从任意固定正时间重新记时，存在常数 $C_0$，使
$$
                 -\int_0^T\!\!\int g_{T^{-1/4}}(R)Q\,ds\,dt
                                       \le C_0\log T.                 \tag{3}
$$

条件 2 直接用 (2)。条件 3 由 $J_\lambda\ge0$ 和下文的初值公式推出条件 2。为证条件 1，取固定的二次幂 $H$，使 $CH^{-1/4}\le1/2$。在 $[T/H,T]$ 上取 $\lambda=T^{-1/4}$，拆为有限个时间加倍的区间，权与条件 1 的权可比，常数只依赖 $H$。因此
$$
 T^{-1/4}\max_{[T/H,T]}L\le
           \tfrac12 (T/H)^{-1/4} L(T/H)+O_H(\log T).
$$
几何迭代即得结论。有界情形同理。条件 1 的左侧也可用 (2) 的带符号表达式**等量替换**。这里只用相邻两端的差。三个检验均未证明对所有流成立。

## 2　为何是这个初值和终点差

写 $a_\lambda(r)=\int_\lambda^\infty(\mu^4+r^2)^{-1/2}\,d\mu$，则
$$
 a_\lambda'(r)=-r g_\lambda(r),\qquad
 a_\lambda(r)-2r^2g_\lambda(r)=\frac{\lambda}{\sqrt{\lambda^4+r^2}} .
$$
第二式对 $\mu/\sqrt{\mu^4+r^2}$ 求导再积分即可。按[局部平衡式 (5) 至 (7)](Charge.zh.md)所用的关系，密度应为
$$
 e a_\lambda(R)+ e p\int_0^p g_\lambda(\sqrt{e^2+y^2})\,dy
         =\int_\lambda^\infty\frac{e\sqrt{\mu^4+R^2}}{\mu^4+e^2}\,d\mu .
$$
右边由对 $y$ 的初等积分得到。原证明只用 $a'=-rg$ 和 $w=a-2r^2g$，因此直接给出 (2)。在 $\lambda>0$ 时积分和任意有限次空间微分均有可积尾部。

**尺度导数。** 对任意非直线的解析闭曲线，若曲率有 $Z$ 个不同零点，重零点也只计一次，则
$$
 \boxed{\displaystyle
  -\lambda\partial_\lambda J_\lambda\ \longrightarrow\ \pi Z,\qquad
  J_\lambda=\pi Z\log(1/\lambda)+O(1).}                                \tag{4}
$$
对有限解析弧，端点零只计一半。写
$$
 -\lambda\partial_\lambda J_\lambda
       =\int\frac{\lambda e |p|}{\lambda^4+e^2}\,ds+\mathcal E,\qquad
 0\le\mathcal E\le\lambda L ,
$$
余项用 $\sqrt{\lambda^4+R^2}-|p|\le\sqrt{\lambda^4+e^2}$。第一项沿曲率单调区间化为对 $|dk|$ 的积分，且
$$
      \int_0^\infty\frac{\lambda(k^2/2)}{\lambda^4+k^4/4}\,dk
          =\sqrt2\int_0^\infty\frac{z^2}{1+z^4}\,dz=\frac\pi2 .
$$
任一固定正下端到无穷的尾部为 $O(\lambda)$，故每个零点从两侧各贡献 $\pi/2+O(\lambda)$。恒定曲率情形直接成立。于是第一式的误差为 $O(\lambda)$，对 $d\lambda/\lambda$ 积分得第二式。任意光滑流的正时间切片解析性见[应力积分第 4 节](Charge.zh.md)。

这也解释了[先前式 (4)](Charge.zh.md)中固定尺度时间上确界的隐含要求。如果把 (3) 的积分上限改成任意 $u\le T$ 后再取上确界，由 (2) 得 $J_{T^{-1/4}}(u)\le C\log T$，$C$ 独立于 $u$。固定任意正 $u$ 令 $T\to\infty$，(4) 将推出 $Z(u)$ 一致有界。对先前的平均权用[相应的首项](ChargeProfiles.zh.md)结论相同。目前的 (3) 只在上限 $T$ 读取，证明中不再需要这样一个逐时限制。

## 3　从闭合图形到对数增长的流

令 $P,\gamma$ 为[振子](Average.zh.md)的周期和 $u^2/2$ 的周期平均。由第一积分或贝塔积分，
$$
    C_*=\int_0^\infty\frac{dz}{\sqrt{1+z^4}}=P/4,\qquad
                \gamma P^2=8\pi .
$$
第一式也可用 $x=z/\sqrt[4]{1+z^4}$ 得到贝塔积分，再用倍角公式。由 $a_0(r)=C_* r^{-1/2}$，$g_0(r)=C_* r^{-5/2}/2$，闭合自相似解以速率 $a>0$ 膨胀并允许旋转时，(2)、(4) 给出
$$
                       \int \frac{Q}{R^{5/2}}\,ds
                         =\frac{2\pi a Z}{C_*}=a\gamma P Z.          \tag{5}
$$
事实上 $J_\lambda(hX)=J_{h\lambda}(X)$，且 $G_\lambda\to0$。零点处的支配函数、二阶和三阶曲率零点的处理见[闭合求和公式](ChargeProfiles.zh.md)。此处权的 $g_\lambda\le g_0$，$\lambda/\sqrt{\lambda^4+R^2}\le1/\sqrt R$，故相同论证适用。

对[任意转数的对数增长例子](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/Research/AllTurnLimits/README.zh.md)，沿用 $\rho=(C+2t)^{1/4},\ \tau=\log\rho$，开剖面的旋转频率为 $\omega>0$。则
$$
 \boxed{\displaystyle
  \lim_{T\to\infty}\frac{\int_T^{2T}G_{T^{-1/4}}\,dt}{\log T}
     =\omega\int_{2^{1/4}}^{4^{1/4}}\frac{dz}{\sqrt{z^4+1/4}}>0.}     \tag{6}
$$
对于任意固定的闭合自相似解，该极限为零。对于对数增长的例子，这个极限乘以 $2^{5/4}$ 再除以右边的积分，正好得到 $\lim L(T)/(T^{1/4}\log T)$。所以条件 1 中允许的对数本身会被用到。

**证明。** 在归一化弧长 $x=s/\rho$ 中写 $r=\rho^2 R,\ f=\rho^3 F,\ \ell=L/\rho$。令 $\lambda=T^{-1/4},\ z=\lambda e^\tau$。直接换元得
$$
 G_\lambda\,dt=2\int\frac{z f^2}{\sqrt{z^4+r^2}}\,dx\,d\tau .
$$
在最后固定长度的 $\tau$ 区间内，$\ell=8\omega\tau+O(1)$，$\int|r-1/2|dx=O(1)$，可将 $f^2$ 换为 $1/4$，时间积分的误差为 $O(\sqrt{\tau})$。这是[原来的 (7)、(8)、(11)](ChargeProfiles.zh.md)和 Cauchy 不等式的直接结论，$z$ 在紧的正区间内。故 $\ell/\log T\to2\omega$，再用 $dz=z\,d\tau$ 得 (6)。固定闭合自相似解只用缩放，归一化速度和长度都在有界集内。两者的差异已经出现在单个时间加倍区间中。

更精确地，若选已进入上述渐近区间的固定零时刻，则
$$
 \begin{aligned}
 \lim_{T\to\infty}\frac1{\log T}\int_0^T G_{T^{-1/4}}\,dt
        &=\omega\big(\sqrt2 C_*-a_{2^{1/4}}(1/2)\big),\\
 \lim_{T\to\infty}\frac{-1}{\log T}
                 \int_0^T\!\!\int g_{T^{-1/4}}(R)Q\,ds\,dt
        &=\sqrt2 C_* \omega-\tfrac32\pi<0.                            \tag{7}
 \end{aligned}
$$
第一式把 (6) 的积分区间换为 $[0,2^{1/4}]$。在更早的窗口，$r$ 有统一正下界，每单位 $\tau$ 的 $\iint f^2$ 为 $O(1+\tau)$，权有因子 $z$，所以把 $z\le\varepsilon$ 的部分除以 $\log T$ 只损失 $O(\varepsilon)$。第二式中，初态的六个简单零点由 (4) 贡献 $3\pi/2$。终态的 $J_{T^{-1/4}}(T)/\log T$ 趋于 $\omega a_{2^{1/4}}(1/2)$，因为在归一化坐标中正则尺度趋于正数，用[两臂估计 (8)](ChargeProfiles.zh.md)把密度换成单位圆的密度只损失 $O(1)$。代入 (2) 即得。严格符号由原有频率界 $\omega<0.116$ 及 $C_*\le2$ 得出。

因此在已知达到对数增长的流上，有符号检验 (3) 的数值最终严格为负，实际耗散却恰有一份对数。二者差别由初、终两个截面准确给出。
