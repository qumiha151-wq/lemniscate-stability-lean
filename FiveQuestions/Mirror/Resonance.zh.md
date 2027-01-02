# 共振阶数增加时，首个允许的谐波仍然不消失

[二次范围的定理](Quadratic.zh.md)借助[反演和正系数估计](Coefficients.zh.md)将非圆紧区间的条件放宽到 $m\ge C n^2$，三图形计数相应放宽到 $M\ge C N^2$。

[统一的两个转角](DiskReturns.zh.md) · [一次通过与固定阶数证明](README.zh.md) · [计数结论](ThreeFamilies.zh.md)

设 $m,n$ 互素，$m$ 为一个支撑周期内快振子周期数，$n$ 为[圆盘转数](DiskReturns.zh.md)。这里使用平均轴比 $t$ 在 $(0,1)$ 的紧子区间中的情形。令
$$
     \varepsilon=\frac{n}{mP},\qquad \ell=\sqrt{\varepsilon}.
$$

**定理。** 对每个这样的紧区间，存在 $c>0$，使 $\varepsilon$ 充分小、$n\ell\le c$ 时，给定[反射稿第 4 节](README.zh.md)的作用量标记 $j_0$，恰有两个支撑返回。两者都有镜面且 $b=0$，没有其他非对称解。不要求 $n$ 有固定上界。两支上的转角公式 (17) 仍在二阶导数意义下一致成立，误差 $O(\varepsilon)$ 用的是本篇的 $\varepsilon$。

关键是区别两种误差。能量和角动量的微小变化，单次返回时是一阶谐波。经过 $n$ 次返回，前 $n-1$ 阶全部相消。要比较第 $n$ 阶上所有可能的乘积，直接对每一步使用最坏的小分母界会丢掉首项。本篇用同一个正系数级数同时估计主项和误差。小分母保留在主项里。

## 1　规范和返回方程

把[反射稿 (11) 至 (14)](README.zh.md)的慢时间单位改成**一次**半周。快截面的时间步长为 $\Delta=P\varepsilon=n/m$，$e_*=2\omega/\pi$，$p(e)=\pi e/(2\omega)$，$j_0=\sqrt c\,e_*t/(1+t^2)$。这里 $c=3\gamma$ 在振子公式中仍指固定常数，定理中的小上界以下用 $c_0$。令 $k$ 是最接近 $m/n$ 的整数，$\tau=k\Delta,\ a_0=\tau-1$，$b=\varepsilon^2\beta$。过 $k$ 个快周期再在慢相位中扣去半周，一次映射的时间、作用量和轴角增量为 $d_s,d_e,d_j,d_\vartheta$。

> 本文所用的一次通过估计只在慢时间长 $1+O(\varepsilon)$ 的区间上，没有 $n$ 次迭代的误差。反射稿第 3 节中，$1/n$ 换为 $1$，$m/(2n)$ 换为 $1/(2\Delta)$，离入射和出射点的距离可以固定。相位基准可为任意实数，最近快截面的误差至多 $\Delta/2$，它只给首频乘以模有统一正上下界的因子。无需 $1/\Delta$ 是整数。以下列出所需的全部输入。

置 $p'=dp/de$，$S_0(e,j)=p(e)/2+i r(e,j)$，其中 $r$ 是[复临界高度](Passage.zh.md)。
对 $\mathbf c=(e,j,\beta)$，以上横线表示 $s$ 中的零频。均值方程为
$$
 M(\mathbf c)=(\bar d_s-a_0,\ \varepsilon^{-2}\bar d_e,\
                         j+\bar d_j/2-j_0)=0.
$$
有唯一的近旁解 $\mathbf c_m=(e_m,j_m,\beta_m)=(e_*,j_0,0)+O(\varepsilon)$，$DM$ 的逆有界，$\bar d_s=\tau-p(e)+O(\varepsilon)$，其他三列均值为 $O(\varepsilon^2)$。这些结论及固定阶导数界由反射稿 (11) 得到。取
$$
 S_m=S_0(e_m,j_m),\quad \mu=e^{-\kappa\operatorname{Im}S_m/\varepsilon},
 \qquad X=\mu\exp[-i\kappa(s-S_0(e,j)+S_m)/\varepsilon].
$$
$\mu\le e^{-c_1/\varepsilon}$。用 $X^+$ 表示共轭侧变量。由该稿 (12)、(13) 有
$$
 \begin{split}
 d&=\bar d+D^-(X,\mathbf c)+D^+(X^+,\mathbf c),\\
 D^-(0,\mathbf c)&=0,\qquad D^-_e=O(\ell),\qquad D^-=O(1),\\
 A_m&=\ell^{-1}\partial_XD^-_e(0,\mathbf c_m),\qquad
 B_m=\partial_XD^-_j(0,\mathbf c_m),\qquad |A_m|,|B_m|\asymp1,\\
 d^-_s&=\tau-p(e+d^-_e)+S_0(e+d^-_e,j+d^-_j)-S_0(e,j)
                       +\varepsilon U_m(X,\mathbf c),\quad U_m=O(1).
 \end{split}                                                          \tag{1}
$$
$d^-=\bar d+D^-$。所有全纯界均在固定小复域成立。最后一式描述复临界点本身的移动，少掉这一项就会把作用量变化的量级算错。

写 $s_i=s+i a_0+\sigma_i$，设 $\sigma_i,e_i,j_i$ 是长度 $n$ 的列。仍以角括号表示离散平均。用 $\partial f_i=f_{i+1}-f_i$，求解
$$
 \partial\sigma_i=d_s(i)-a_0,\qquad \partial e_i=d_e(i),\qquad
 \partial j_i=d_j(i)-\Lambda,\qquad
 \langle\sigma\rangle=0,\quad \langle j\rangle+\Lambda/2=j_0.          \tag{2}
$$
这里 $d(i)$ 在 $(s_i,e_i,j_i,\beta)$ 求值，$\Lambda=\langle d_j\rangle$。因为 $na_0=(nk-m)\Delta$，最后的 $\Lambda=0$ 正是支撑返回。

令 $\zeta=e^{2\pi i m/n}$，把 $x=\mu e^{-i\kappa s/\varepsilon},\ y=\mu e^{i\kappa s/\varepsilon}$ 先当作独立复变量。各站用
$$
       X_i=x\zeta^i\exp[-i\kappa(\sigma_i-S_0(e_i,j_i)+S_m)/\varepsilon]
$$
及共轭侧的相应替换。在 $x=y=0$ 上各站的解同为 $\mathbf c_m,\ \sigma_i=0,\ \Lambda_0=\bar d_j(\mathbf c_m)$。均值线性化用 $DM$。在零平均列上，先看两个作用量，导数为前向差分加 $O(\varepsilon^2)$，故用逆差分的 $2n$ 上界即可解出。再对时间列用一次逆差分。因此全部线性逆至多损失 $\varepsilon^{-1}$ 的固定次幂。均值行在此已按 $M$ 缩放。取未知量的邻域半径为 $\varepsilon$ 的充分大固定次幂，使线性逆迭代压缩。取更大的固定 $K_0$，则在 $|x|,|y|\le\varepsilon^{K_0}$ 内有唯一近旁解，解析且有界。因为各指数在未知量半径小于 $\varepsilon^2$ 时有界，求两次导数至多损失 $\varepsilon^{-1}$ 的固定次幂，这些选择与 $m,n$ 无关。

这里也核对经过解图的实际候选。按[圆盘定理第 4、5 节](DiskReturns.zh.md)，实际返回的修正半径和修正能量在各步仅指数小地变化，每隔 $k$ 个快周期圆盘角增加 $2\pi+O(\varepsilon)$，$n\varepsilon=o(1)$。在偏心率离零有正距离的范围中，可从相位接近零的快截面起步，连续取 $n$ 段而不离开时间图表。第 $n$ 段后相差 $nk-m$ 个快截面，这些截面都在同一小图表中，故确实得到 (2)。相应各站的 $e,j$ 趋近同一基准数据，$\beta$ 指数小。它们还要落在刚用的高次幂邻域中，这可从 (2) 本身看出。在实参数上，非零频及其固定阶导数均指数小。两个作用量的零平均部分用 $2n$ 的差分逆估计，均值函数关于 $e,j$ 的导数为 $O(\varepsilon^2)$，故可吸收，两个零平均部分都是指数小量。时间列随之也指数小。均值用 $DM$ 可逆性得到相对 $\mathbf c_m$ 的指数小偏差。于是局部唯一性覆盖所有候选。

反演与循环移标同[反射稿第 4 节](README.zh.md)。特别地 $\Lambda$ 在实相位 $s$ 上为奇函数，周期 $\Delta/n$，而在独立变量中的展开
$\Lambda=\sum \lambda_{hl}x^h y^l$ 只有 $h-l$ 为 $n$ 的倍数的项。下两节证明首个可能的频率确实出现。

## 2　一个正系数比较

全部级数只算至 $T^n$。写 $p\preceq P$ 表示每次的系数绝对值均由右边的非负系数控制。对 $1\le h<n$ 置
$$
 d_h=|1-\zeta^h|^2,\qquad 16/n^2\le d_h\le4 .
$$
下界由相位互素以及 $\sin(\pi/n)\ge2/n$。定义
$$
 H(T)=\sum_{h=1}^n a_hT^h=T e^{B(T)},\qquad
            B(T)=\sum_{h=1}^{n-1}\frac{a_h}{d_h}T^h .                \tag{3}
$$
这是逐次确定的正系数级数，$a_1=1$，$a_h\ge a_{h-1}/4$。$n=1$ 时 $B=0$。取待定的大常数 $K$，写
$$
 \lambda=1-K\ell,\quad \theta=1+4K\ell,\quad
 H_*=H(\theta T),\quad B_*=B(\theta T),\quad V_*=T e^{\lambda B_*}.
$$
下文总使 $K n\ell$ 充分小。由 (3)，
$$
        H_*\preceq 4 B_*\quad(\text{至 }n-1\text{ 阶}),\qquad
        B_*\preceq n^2 H_*/16,\qquad H_*\preceq 3 V_* .              \tag{4}
$$
最后一式只需 $\theta\lambda^{-n}\le3$，逐项比较 $B_*^p$ 的系数。注意 $H_*/\theta$ 的第 $h$ 项是 $\theta^{h-1} a_h$。为使第 $n$ 项与 $a_n$ 相差很小，必须控制整个系数增长，不能只看通常的收敛半径。

对任一预先固定的常数 $C$，置
$$
           \mathcal D_C(B_*)=C\ell+\sum_{j\ge1}(C\ell B_*)^j.
$$
先取 $K\ge 8(C+1)$，再令 $n\ell$ 足够小，有
$$
                V_* (1+\mathcal D_C(B_*))\preceq\lambda H_* .         \tag{5}
$$
证明只用单变量比较。把 $B_*$ 暂时当作变量 $b$，比较
$e^{\lambda b}(1+C\ell+\sum_{j\ge1}(C\ell b)^j)$ 与 $\lambda\theta e^b$。对 $0\le p\le n$，左边的 $b^p$ 系数乘 $p!$ 至多
$$
 (1+C\ell)\lambda^p
         \sum_{j=0}^p(C\ell p/\lambda)^j
       \le \frac{(1+C\ell)\lambda^p}{1-C\ell p/\lambda}
       \le 1+C\ell\le\lambda\theta .
$$
倒数第二步用 $\lambda^p\le1/(1+pK\ell)$ 和
$(1+pK\ell)(1-C\ell p/\lambda)\ge1$。这就证明了 (5)。

还可用更短的递推验证这一比较。把左边向上放宽为 $(1+C\ell)e^{\lambda b}/(1-C\ell b)$。若 $P_p$ 是后面分式的 $p$ 次系数乘 $p!$，有
$$
             P_0=1,\qquad P_p=\lambda^p+C\ell p P_{p-1}.
$$
由 $pK\ell\le1$ 得 $\lambda^p\le1-pK\ell/2$，故逐次 $P_p\le1$。[Lean](Lean/ResonanceBound.lean) 核验了此递推、上界和代入非负多项式后的逐项相加。

还可从第一个证明读出
$$
      V_* \mathcal D_C(B_*)\preceq C' n\ell H_* .                    \tag{6}
$$
例如在上式去掉常数贡献 $\lambda^p$，剩余至多为 $C' n\ell$。以下同一种界中 $C$ 允许增大固定次数。所有常数在选 $K$ 前确定，(4) 的常数独立于 $K$。

## 3　一次消去与两个精度层次

只取 $y=0,\ x=\ell T/C_m$，其中
$C_m=-i\kappa p' A_m$，模的上、下界均为正的固定数。写
$$
 u_i=\frac{e_i-e_m}{\varepsilon},\qquad
 v_i=\frac{j_i-j_m}{\ell},\qquad
 W_i=-i\kappa\frac{\sigma_i-S_0(e_i,j_i)+S_m}{\varepsilon},
 \qquad V_i=T\zeta^i e^{W_i}.
$$
则 $X_i=\ell V_i/C_m$。到第 $n-1$ 阶各站正阶系数相差 $\zeta^{ih}$，均值为零，$\beta,\Lambda$ 等于常数项。令 $\partial^- f_i=f_i-f_{i-1}$，$Q_i=-\partial^-\partial W_i$，故第 $h$ 阶 $Q_i^{[h]}=d_h W_i^{[h]}$。无下标时指第零站。将 (1) 最后一式代入 (2)，得
$$
 \begin{split}
    \partial W_i &=i\kappa p' u_{i+1}+G_i,\\
    Q_i &=-i\kappa p'\partial u_i-\partial^- G_i .                   \tag{7}
 \end{split}
$$
$G_i$ 是
$(\ell V_i,\ell^2 u_i,\ell v_i,\ell^2 u_{i+1},\ell v_{i+1})$
的常数项为零的一致有界解析函数，在固定小复域成立。确实，复时钟 $S_0$ 在相邻站的变化精确抵消，剩下 $U_m$ 和
$$
 \frac{S_0(e_{i+1},j_{i+1}+\Lambda_0)-S_0(e_{i+1},j_{i+1})}{\varepsilon},
$$
后者是 $O(\varepsilon)$ 的解析函数。这里用到 $p$ 是线性函数。

我们对 $1\le h<n$ 归纳证明
$$
       |u_i|,\ |v_i|\ \preceq L B_*,
       \qquad Q-H\preceq\lambda H_*-H .                              \tag{8}
$$
式中对一列写绝对值只表示逐系数取模，$L$ 是固定大常数。第二项是对复系数误差的估计，较只估计 $Q$ 的绝对值更强。由它到 $h-1$ 阶的结论及 (3)，
$$
       W-B\preceq\lambda B_*-B\quad(\text{到 }h-1\text{ 阶}),
       \qquad V-H\preceq V_*-H\quad(\text{到 }h\text{ 阶}).           \tag{9}
$$
第二步用指数的非负 Taylor 系数，先展开 $e^B(e^{W-B}-1)$。右边差的系数非负，因 $\lambda\theta\ge1$。各站的 $V_i$ 都由 $V_*$ 控制。

### 作用量行

从 (1)、(2) 在第 $h$ 阶及以下得到
$$
 \partial u_i-\frac{A_m}{C_m}V_i,\quad
 \partial v_i-\frac{B_m}{C_m}V_i
                       \quad\preceq\quad V_*\,\mathcal D_C(B_*).      \tag{10}
$$
先假设本阶 $u,v$ 也在待证上界中。非零频部分除去首项后，每项有一个 $V_i$，还至少有一个 $\ell V_i,\ell v_i,\ell^2u_i$ 因子。由固定复域的 Taylor 界及 (4)，它们合计由
$V_*\sum_{j\ge1}(C\ell B_*)^j$ 控制。零频去掉常数后，因 $\bar d_e,\bar d_j=O(\varepsilon^2)$，除以各自尺度后的共同界为
$$
       C\ell^2\sum_{j\ge1}(C\ell B_*)^j.
$$
拿出一个 $B_*$，用 $B_*\preceq 3 n^2 V_*/16$ 及 $\ell^3 n^2\le\ell$，便并入 (10)。

核对这一暂设。先取 $L$ 大于两个首项系数模上界的十倍加十。右边的常数 $C$ 可以依赖 $L$。由 (6)、(10)，两个差分在第 $h$ 阶除以 $|\zeta^h-1|$ 后落在 $L B_*^{[h]}$ 之内，因 $\sqrt{d_h}\le2$。这定义一个从本阶系数闭球到自身的映射，所用的 $V_i^{[h]}$ 只依赖低阶的 $W_i$。本阶未知只经零频的线性项进入，收缩常数 $O(n\ell^3)<1/2$。故真实系数满足上界，(10) 成立。这里保证 (6) 足够小只需最后取 $n\ell$ 足够小。

### 相位行

式 (7) 中必须先作差再估计。对 $G_i-G_{i-1}$ 的每一项用乘积差的逐因子展开，被换的因子含有 $\ell$ 乘以 $V_i-V_{i-1}$、$\partial u$ 或 $\partial v$ 中的一项，其余因子由 $C\ell B_*$ 控制。由 (9)、(10)，
$$
         \partial^-G_i\preceq
                C\ell V_* (1+\mathcal D_C(B_*))
                            \sum_{j\ge0}(C\ell B_*)^j .
$$
各次积中的项数至多指数增长，可增大一次 $C$ 将它并入 $V_*\mathcal D_C(B_*)$。于是 (7)、(10) 给
$Q-V\preceq V_*\mathcal D_C(B_*)$。合用 (9) 和 (5)，得到 (8) 的第二项。归纳闭合，$h=1$ 时低阶条件为空。所有上界中只用了 $L$、一次映射的解析界及 (4) 的绝对常数。故可按前述顺序选 $K$ 和 $n\ell$ 的上界。

最后再用 (9) 一次，得到整个证明需要的相对精度
$$
                 |V^{[n]}-a_n|\le (\theta^{n-1}-1)a_n
                                      \le C_6 n\ell\,a_n.            \tag{11}
$$
它不含 $m$ 在模 $n$ 时的任何算术条件，互素已经足够。

## 4　最后一阶与真实零点

第 $n$ 阶各站的未知系数相同。把它们先置零，求三个增量在这阶的平均源项 $s_n,e_n,j_n$。$V^{[n]}$ 不受置零影响。由 (1)、(4)、(6)、(10)、(11)，
$$
       |s_n|\le C\ell a_n,\qquad |e_n|\le C\ell^2 a_n,\qquad
       j_n=\ell\left(\frac{B_m}{C_m}+O(n\ell)\right)a_n.              \tag{12}
$$
这里仍可用 (10) 的**右端估计**，没有求第 $n$ 阶的差分逆。具体地，非零频各项仍有一个 $V_i$，其余因子只用至 $n-1$ 阶的 (4)。$s$ 行的均值部分去掉线性函数 $\tau-p(e)$ 后带 $\ell^2$，与上节处理纯 $B_*$ 乘积的办法相同。余下的 $D^-_s$ 有界且零常数项，故只需给 $\ell V_i$ 的上界。$H_*^{[n]}=\theta^n a_n\le C a_n$。

用 $L_m=D(\varepsilon^{-2}\bar d_j)(DM)^{-1}$，其范数有界。三个均值方程消去第 $n$ 阶未知，得
$$
 \left(\frac{\ell}{C_m}\right)^n\lambda_{n0}
   =j_n-L_m(\varepsilon^2s_n,e_n,\varepsilon^2j_n/2)^t
   =\ell a_n\left(\frac{B_m}{C_m}+O(n\ell)\right).                    \tag{13}
$$
取 $c_0$ 充分小，括号的模就有统一正下界。这也给出了固定 $n$ 的证明未追踪的 $a_n$ 因子。

回到实相位，以 $\xi=2\pi n s/\Delta$ 为变量。$\Lambda$ 为奇函数，常数频率消失。总次数至多 $n$ 的剩余项是一个纯正弦，幅度 $2|\lambda_{n0}|\mu^n$。由第 1 节的复域，次数 $h$ 的系数模至多 $C\varepsilon^{-K_0h}$。故其余项在 $C^2(\xi)$ 的范数与主幅度之比，至多为
$$
           \exp\{-c_1/\varepsilon+C_7(n+1)\log(1/\varepsilon)\}=o(1).
$$
这里对次数 $h$ 至多损失 $C(h+1)^3$，用 $a_n\ge4^{1-n}$ 及 $n\le c_0/\sqrt{\varepsilon}$ 即得。由奇性，两个零点恰在 $0,\pi$，由导数估计均为简单零点，且无其他零点。它们的 $\beta$ 同样因奇性为零。

### 从参数到图形

每次慢半周任选一个代表快截面，都只相差整数个 $\Delta$，循环移标使平均 $s$ 增加 $a_0$。精确的统一重选生成的平均移动是 $\Delta/n$ 的整数倍。若两条实际返回属于同一轨道，对齐第一串截面后，其余各串都在真实映射下再走 $k$ 步，故余下的快截面差数是同一个整数。[反射稿的标号论证](README.zh.md)因此仍适用。这保证了两个零点给出两张支撑图形，镜像不会交换它们。角度为有理倍 $2\pi$ 时得到两张闭合图形，前提是两支都采用各自满足闭合条件的标记。无需假定两支在同一标记下转角相等。

在两支上，$\alpha=n\pi+n\langle d_\vartheta\rangle$。正则平均的轴角公式只在一步半周上使用，(2) 的解与均值解相差指数小。对 $t$ 的固定小复邻域，$\mu$ 仍指数小，$s=0$ 或 $\Delta/(2n)$ 与 $t$ 无关，故 Cauchy 估计保持二阶导数误差。因此
$$
   \left(\frac mn\right)^2
      \left(\frac{\alpha^\pm_{m,n}(t)}{n\pi}-1\right)
                 =f(t)+O(\varepsilon)
$$
在 $C^2$ 中一致成立。本篇所用的 $t$ 由 $j_0$ 指定，和[圆盘稿](DiskReturns.zh.md)用真实极值读出的轴比相差 $O(\varepsilon)$。两个标号都可用来判定是否处于给定开区间的内部。

**适用范围。** 这里控制的是非退化而且非圆的极限椭圆，允许 $n$ 达到小常数乘 $\sqrt{m/n}$。$n$ 再大时，(5) 的证明不能保证 (11) 足够小。不能由这个估计推出任意长周期的自动镜面对称。[旋转率的稠密性](Rotating.zh.md)已说明后一个命题不成立。
