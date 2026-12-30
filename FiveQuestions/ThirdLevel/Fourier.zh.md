# 第三能级的傅里叶证明

[第三能级结论](README.zh.md) · [精确有理数核验](fourier.py) · [Lean 引理](Lean/README.md)

同一个结论可以避免求解初值问题。这里对零转数扇区构造一个只用前三个频率的检验函数。余下各频率整体处理，最后核对三个实变量上的初等不等式。计算用整数和有理数，覆盖 1,682 个末端小盒。和[双向积分证明](README.zh.md)相比，省去了浮点积分、轨道截面、局部根分离及旋转率估计。代价是最后要引用[伯努利双扭线附近的收缩估计](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/Research/BernoulliBall/BernoulliBall.md)，后者也包含有限的有理数检查。

## 1　从相似方程到一个与相似无关的不等式

把弧长周期缩放到 $2\pi$，以 $\langle\cdot\rangle$ 表示周期平均，所有 $L^2$ 范数用平均测度。记有向曲率为 $k$，并写
$$
 \mu=\langle k^2\rangle=\frac{U}{4\pi^2},\qquad
 F=k''+k^3/2,\qquad
 \mathcal D=2\langle F^2\rangle-\mu\langle kF\rangle .
$$
在自由弹性流上，$\mathcal D$ 是 $-\partial_\tau\mu$，这里 $d\tau/dt=(2\pi/L)^4$。这是对长度和弯曲能分别求导的结果，见[归一化方程](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/Research/BernoulliBall/BernoulliBall.md)。无论是否伴随转动，自相似解都满足 $\mathcal D=0$。

设转数为零。写 $l=k/\sqrt\mu$，令 $r^2$ 为 $l$ 在绝对频率至少为 $2$ 的各项所占的平方范数。换言之，第一谐波占比为 $1-r^2$。

**耗散定理。** 对任意光滑闭浸入，如果转数为零且
$$
          2.87\le\mu\le4,\qquad r\ge0.138 ,
$$
就有 $\mathcal D>1/500$。

检验的对象为
$$
 H=l''+\mu(l^3/2-l/4),\qquad
 \mathcal D=2\mu\big(\|H\|_2^2-\mu^2/16\big).                       \tag{1}
$$
因此需要把 $\|H\|_2$ 与 $\mu/4$ 分开。若直接展开平方，高阶项的符号难于控制。以下只对 $H$ 配对一次，把检验函数的高频取成曲率高频的相反数。这样分部积分便留下有利的高频导数平方。

**应用于第三能级。** 先说明耗散定理如何使用。

- 当 $\mu\le2.87$ 时，$U\le 4\pi^2+74$，原项目[低能量结论](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/LengthGrowth/Research/BernoulliBall/BernoulliBall.md)适用。
- 当 $2.87\le\mu\le4$ 时，零转数自相似解只能有 $r<0.138$。第 2 节将证明，此时调整起点后 $\|k-K\|_2<0.325$，$K$ 是同周期的伯努利双扭线曲率。于是仍可使用同一篇稿子的局部收缩结论。

这里所用的旧结论断言曲率与 $K$ 的距离在对起点取最小后趋于零。沿相似解，该距离在固定定向下恒定，故已为零。再由平面曲线基本定理得一次伯努利双扭线。非零转数部分由原有[一转定理](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/OneTurn/Proof.md)与总转角的柯西不等式给出。这样再次得到
$$
                U_3=16\pi^2 ,
$$
等号曲线只有二重圆。这里计入了多重覆盖。这个应用和耗散定理本身的依赖有所区别，耗散定理不使用局部收缩结论。

## 2　闭合给出的两个限制

对 $j\ge1$ 写 $E_j(z)=\sqrt2\operatorname{Re}(z e^{ijx})$。因此 $\|E_j(z)\|_2=|z|$。平移起点，令
$$
 l=P+h,\quad P=E_1(a)+E_2(B)+E_3(C),\quad
 a\ge0,\quad b=|B|,\quad c=|C|,\quad d=\|h\|_2,\qquad
 u=r^2=b^2+c^2+d^2=1-a^2 .                                    \tag{2}
$$
$h$ 仅有绝对频率至少为 $4$ 的项。取均值为零的转角提升 $\theta$，令 $p=a\sqrt\mu$，
$\eta=\theta-\sqrt2p\sin x$。闭合等价于 $\langle e^{i\theta}\rangle=0$。不等式 $x^2+\pi\cos x\ge\pi^2/4$ 给出
$$
 \pi^2/4\le\langle\theta^2\rangle\le p^2+(\mu-p^2)/4 .
$$
这里的标量不等式见[双向证明第 2.1 节](README.zh.md)。故 $1.39<p\le2$ 且 $r<0.72$。

### 2.1　对第二谐波的限制

以下用 $J_j$ 表示第一类贝塞尔函数，在本节中也可直接按幂级数定义。记 $z=\sqrt2p$。展开 $e^{iz\sin x}$ 得
$$
 \cos(z\sin x)=J_0(z)+2\sum_{j\ge2,\ j\ {\rm even}}J_j(z)\cos(jx),\qquad
 \sin(z\sin x)=2\sum_{j\ge1,\ j\ {\rm odd}}J_j(z)\sin(jx).
$$
闭合等式在 $\eta=0$ 处作一次展开，实部和虚部的余项绝对值均至多为
$\|\eta\|_2^2/2\le(\mu/2)(b^2/4+c^2/9+d^2/16)$。因 $E_2(B)$ 的零均值原函数的余弦项为 $\sqrt2\operatorname{Im}(B)\cos(2x)/2$，取虚部得
$$
 \frac{J_2(z)}{\sqrt2}|\operatorname{Im}B|
 \le \left(2\sum_{j\ge4,\ j\ {\rm even}}\frac{J_j(z)^2}{j^2}\right)^{1/2}d
       +\frac{\sqrt\mu}2\left(\frac{b^2}4+\frac{c^2}9+\frac{d^2}{16}\right).
$$
下文使用
$$
 |\operatorname{Im}B|^2\le Y=\min\{b^2,(0.17d+1.04b^2+0.46c^2+0.26d^2)^2\}. \tag{3}
$$
只需 $J_2(z)>0.345$ 和括号开方后小于 $0.04$。

### 2.2　第一谐波占比足够高时

设 $2.87\le\mu\le4$ 且 $r<0.138$。取 $v=\sqrt\mu\,r$，从实部得到
$$
 |J_0(z)|\le C_3\sqrt{v^2-\mu b^2}+v^2/18+(1/8-1/18)\mu b^2,\qquad
 C_3^2\ge 2\sum_{j\ge3,\ j\ {\rm odd}}J_j(z)^2/j^2 .
$$
对 $p\le2$ 可取 $C_3=0.133$，对 $p\le1.76$ 可取 $C_3=0.103$。两种情况下右边至多为 $C_3 v+v^2/18$，由 $\sqrt{v^2-y}\le v-y/(2v)$ 及 $v\le0.276$ 即得，$v=0$ 时直接成立。第一次代入得 $|J_0|<0.042$，从而 $p<1.76$。现在 $v=pr/\sqrt{1-r^2}<0.246$，第二次代入得 $|J_0|<0.031$，从而 $p<1.744$。于是
$$
             1.67<p<1.744,\qquad v<0.243 .
$$

对伯努利曲率 $K$ 取首项为正的余弦。它半周反号，所以没有偶次谐波。由 $\langle K^2\rangle=9/\pi$，
$K''=-2K^3/9$ 和 $K'^2+K^4/9=9b_*^4$，有 $\langle K'^2\rangle=6b_*^4$，其中 $b_*=(2/\pi)\int_0^1(1-y^4)^{-1/2}dy$。因此首项外的平方范数至多为 $(6b_*^4-9/\pi)/8<0.077^2$，首项系数在 $(1.69,1.70)$ 内。分开首项得到
$$
              \|k-K\|_2^2 < 0.054^2+(0.243+0.077)^2 <0.325^2 .
$$

### 2.3　前面用到的常数

写 $t=z^2/4$，则
$$
 J_j(z)=\frac{(z/2)^j}{j!} B_j(t),\qquad
 B_j(t)=\sum_{k\ge0}\frac{(-t)^k j!}{k!(j+k)!}.
$$
在 $0<z\le2\sqrt2$ 上，$J_0$ 严格下降，$J_j$ 对 $j\ge2$ 严格上升。前者由 $J_0'=-J_1$ 和交错级数得到。后者用 $zJ_j'=jJ_j-zJ_{j+1}$。对 $j\ge3$ 用 $j(1-2/(j+1))>4/(j+1)$。对 $j=2$，$B_2(t)-t B_3(t)/3$ 至少为 $1-2t/3+t^2/8-t^3/90$，在 $[0,2]$ 递减且为正。

[有理数检查](fourier.py)中的 `preliminary` 按上式取到下标 7 或 8，用单调性给出上面的端点界。对步长为 $2$ 的剩余和从 $j\ge5$ 起用 $(z/2)^j/j!$，相邻上界之比不超过 $1/20$。对 $b_*$ 令 $y=\sin t$，展开被积函数得到
$$
 b_*=\sqrt{2/3}\sum_{j\ge0}
       \binom{4j}{2j}\binom{2j}{j}/(4^{3j}9^j).
$$
括号内的级数保留 $j<9$，尾和不超过 $9/(8\cdot9^9)$。

## 3　只配对一次

固定形状 $l$。选三个非负参数 $s,g,\iota$，这里 $s$ 是实常数，弧长坐标一直记为 $x$。令
$$
 f=\iota\operatorname{Re}B+E_1(sa)+E_3(sga-sC),\qquad
 N=\|f-h\|_2,\qquad
 \mathcal E=\langle H(f-h)\rangle-\mu N/4 .                         \tag{4}
$$
对第一频率和第三频率取相反权重有一个好处。下式中所有含 $\operatorname{Re}(B^2\overline C)$ 的项都精确消失。第二频率的实部则放进常数项，因为它控制着 $\langle P^3\rangle$ 的主项。所用三组常数为

| $r$ 的区间 | $s$ | $g$ | $\iota$ |
|---|---:|---:|---:|
| $[0.138,0.30]$ | $2/5$ | $3/10$ | 1 |
| $[0.30,0.54]$ | $1/2$ | $1/4$ | 0 |
| $[0.54,0.72]$ | $1$ | 0 | 0 |

令 $\mathcal F_\mu(P)=P''+\mu(P^3/2-P/4)$，$\widehat Z_j=\langle Ze^{-ijx}\rangle$。精确展开
$$
\begin{aligned}
 \langle H(f-h)\rangle
 &=\langle \mathcal F_\mu(P) f\rangle
     +\|h'\|_2^2+\mu d^2/4\\
 &\quad -\mu\langle (P^3/2-3P^2f/2)h\rangle
       -3\mu\langle (P^2-Pf)h^2\rangle/2\\
 &\quad -\mu\langle(3P-f)h^3\rangle/2-\mu\langle h^4\rangle/2 .
\end{aligned}                                                       \tag{5}
$$
先从二次乘积移出均值。令 $D=9-5\mu/4+3\mu c^2/4$，$X=\operatorname{Re}C$，$Y_0=(\operatorname{Im}B)^2$，$\kappa=3/(2\sqrt2)$。直接乘开前三个频率得到
$$
\begin{aligned}
 &\langle\mathcal F_\mu(P) f\rangle+3\mu d^2\langle Pf\rangle/2\\
 &= sa^2(-1+\mu/2+3\mu u/4)
   +\frac{s g\mu a^2}4(a^2+3 b^2-6Y_0)
   +sD c^2+sa X(\mu a^2/2-gD)\\
 &\qquad+\iota\kappa\mu a\left(a(b^2-Y_0)
                  +2\operatorname{Re}B\operatorname{Re}(B\overline C)\right).
\end{aligned}                                                       \tag{6}
$$
例如 $\sqrt2\widehat{(P^3/2)}_1$ 中的混合项为 $3(a^2 C+B^2\overline C)/4$，$\sqrt2\widehat{(P^3/2)}_3$ 的相应源项为 $(a^3+3aB^2)/4$。用
$$
 N\le sa+\frac{s^2|ga-C|^2+\iota^2b^2+d^2}{2sa}
$$
保留 $X$ 的一次项。它与 (6) 合并后，系数成为
$sa(\mu a^2/2-g(D-\mu/(4a)))$。取 $|X|\le c$，$Y_0\le Y$ 和 $\operatorname{Re}B\operatorname{Re}(B\overline C)\ge-b^2c$。

## 4　剩余频率的代价

令 $h=(Z+\overline Z)/\sqrt2$，$Z=\sum_{n\ge4}z_n e^{inx}$，$p_n=|z_n|$。定义
$$
 d^2=\sum p_n^2,\quad z_*^2=\sum(n^2-16)p_n^2,\quad
 T_j^2=\sum_{n\ge4+j}p_n^2 .
$$
于是 $\|h'\|_2^2=16d^2+z_*^2$。以下所有求和都可先截断，再用光滑性过渡到极限。

设 $R_n$ 是 $\sqrt2|\widehat{(P^3/2-3P^2f/2)}_n|$ 在 $4\le n\le9$ 时的上界，$M_j$ 是 $|\widehat{(P^2-Pf)}_j|$ 在 $1\le j\le6$ 时的上界。具体取值放在第 6 节。一次项损失至多为 $\mu d\|R\|_2$，这里是六维欧氏范数。对二次项，由于 $Z^2$ 从第八频率才开始，
$$
 |\widehat{h^2}_j|\le dT_j\quad(1\le j\le6),\qquad
 \sum_{j=1}^6(2j+7)T_j^2\le z_*^2 .
$$
第二式来自 $\sum_{j=1}^{n-4}(2j+7)=n^2-16$。因此去掉均值后的损失至多为
$3\mu d z_*\big(\sum M_j^2/(2j+7)\big)^{1/2}$。

对于三次项，令
$$
 L_j=\sup_{n\ge5}\sqrt{\frac{(n-7-j)_+}{n^2-16}},\qquad -3\le j\le3 .
$$
对指标对使用柯西不等式，
$$
 \sum_{m,n\ge4} p_m p_n p_{m+n+j}
 \le d^2\sqrt{\sum_{k\ge5}(k-7-j)_+p_k^2}
 \le d^2 L_j z_* .
$$
故对 $1\le j\le3$，$|\langle E_j(w)h^3\rangle|\le\frac32 |w|d^2 z_*(L_j+L_{-j})$。三组括号依次可用 $0.402,0.422,0.496$ 作上界。常数项对应 $\sqrt2 L_0<0.398$。这些界只需核对 $5\le n<50$，以后平方比值不超过 $1/(n+4)$。

对于四次项，按卷积系数中有序对和有序三元组的个数计算，
$$
\begin{aligned}
 \|Z^2\|_2^2
 &\le\sum_{m,n\ge4}(m+n-7)p_m^2p_n^2
 \le d^4+2d^2 z_*^2/9,\\
 |\langle Z^3\overline Z\rangle|
 &\le d^3\sqrt{\sum_{n\ge12}(n-11)(n-10)p_n^2/2}
 \le d^3 z_*/\sqrt2 .
\end{aligned}
$$
这里用 $9(n-4)\le n^2-16$。于是
$$
 \langle h^4\rangle/2
 =3\|Z^2\|_2^2/4+\operatorname{Re}\langle Z^3\overline Z\rangle
 \le 3d^4/4+d^2z_*^2/6+0.708d^3z_* .
$$

写 $h_0=sga$，$w=\iota b$，置
$$
\begin{aligned}
 t={}&3\sqrt{\sum_{j=1}^6 M_j^2/(2j+7)}+0.708d^2\\
 &+\frac{3d}4\left(0.398w+0.402(3-s)a
          +0.422\cdot3b+0.496((3+s)c+h_0)\right).
\end{aligned}
$$
所有含 $z_*$ 的项合在一起的下界就是
$$
 (1-\mu d^2/6)z_*^2-\mu d t z_*
   \ge-\frac{\mu^2 d^2 t^2}{4(1-\mu d^2/6)} .                        \tag{7}
$$
这样高频的逐项信息已经全部消去。

## 5　能量只查两端

将 (5) 至 (7) 代入 (4)，得到
$$
 \mathcal E/s\ \ge\ \Phi(\mu)
     = L + P_b b^2+P_c c^2-a c |W|
              +P_d d^2 - d Z_0-\mu a^2(3g/2+\kappa \iota/s)Y,             \tag{8}
$$
其中
$$
\begin{aligned}
 L&=a^2\big(\mu/2-1+3\mu u/4+g\mu(1+2u)/4\big)
          -\mu a(1+g^2/2)/4,\\
 P_b&=\kappa \iota\mu(a^2-2ac)/s-\mu \iota^2/(8as^2),\\
 P_c&=D-3\mu ga^2/4-\mu/(8a),\\
 W&=\mu a^2/2-g(D-\mu/(4a)),\\
 P_d&=\big(16-5\mu/4+3\mu d^2/4
          -\mu^2t^2/(4(1-\mu d^2/6))\big)/s
              -\mu/(8as^2)-3\mu ga^2/4,\qquad Z_0=\mu\|R\|_2/s .
\end{aligned}
$$
这里 $L$ 只是该行的标量函数。$P_d$ 中的 $3\mu d^2/4$ 来自 $\langle P^2\rangle=1-d^2$ 和四次项均值的合并。

固定 $u,c,d$，其余量 $a,b$ 就已经确定。此时右边关于 $\mu$ 的非仿射项只有一个负绝对值及一个非正倍数的 $\mu^2/(1-\mu d^2/6)$。后者的二阶导数在乘常数前为 $2/(1-\mu d^2/6)^3$。故 $\Phi$ 为凹函数。这里用的是与 $\mu$ 无关的 (3)，完全不需要在改变 $\mu$ 后仍然闭合。

下节验证 $\Phi(2.87),\Phi(4)>1/1000$。于是 $(\|H\|_2-\mu/4)N\ge\mathcal E>s/1000$。由 (2) 和参数表，$N^2\le2$。例如
$N^2\le s^2 a^2+s^2(ga+c)^2+i^2 b^2+d^2\le 1+2s^2gac+s^2g^2a^2$。
用 $s\ge2/5$、$N\le3/2$ 得 $\|H\|_2-\mu/4>1/4000$，从 (1) 得 $\mathcal D>1/500$。证毕。

## 6　可独立核验的代数界

以下显式列出程序里的 $M,R$，以便逐项核算。用 $B,C$ 表示复系数，$b,c$ 表示它们的模。写 $\zeta=\iota\operatorname{Re}B$，这里 $\iota$ 仍是表中第三个**实**参数。前六项用
$$
\begin{aligned}
 M_1&=((1-s/2)a+(1+s/2)c+h_0/2)b+0.708wa,\\
 M_2&=|1-s-sg|a^2/2+ac+0.708wb,\\
 M_3&=(1-s/2)ab+0.708wc,\qquad M_4=b^2/2+ac+ah_0/2,\\
 M_5&=(1+s/2)bc+h_0b/2,\qquad M_6=((1+s)c+h_0)c/2.
\end{aligned}
$$
它们由 $P(P-f)$ 逐项卷积。例如第二项精确为 $(1-s-sg)a^2/2+a C-\zeta B/\sqrt2$。对另一组，把 $P^3/2-3P^2 f/2$ 的正频率系数乘 $\sqrt2$，第 $4$、$5$ 项分别为
$$
\begin{aligned}
 &\tfrac34\left((1-2s-2sg)a^2 B+2aBC-2h_0\overline B C
                 +(1+2s)\overline B C^2\right)
           -\tfrac{3}{\sqrt2}\zeta(aC+B^2/2),\\
 &\tfrac34\left((1-s)a B^2+(1-s-2sg)a^2 C+
                  (1+s)a C^2-h_0a^2\right)-\tfrac{3}{\sqrt2}\zeta BC .
\end{aligned}
$$
取绝对值上界，并对更高四项作相同乘法，得到
$$
\begin{aligned}
 R_4&=\tfrac34\big(|1-2s-2sg|a^2 b+2(a+h_0)bc
                 +(1+2s)bc^2\big)+2.122w(ac+b^2/2),\\
 R_5&=\tfrac34\big((1-s)ab^2+|1-s-2sg|a^2c
                  +(1+s)ac^2+h_0a^2\big)+2.122wbc,\\
 R_6&=b^3/4+3ab(c+h_0)/2+1.061wc^2,\\
 R_7&=\tfrac34(1+s)(ac^2+b^2c)+3h_0(b^2/2+ac)/2,\\
 R_8&=\tfrac34(1+2s)bc^2+3h_0bc/2,\qquad
 R_9=(1+3s)c^3/4+3h_0c^2/4.
\end{aligned}
$$

**盒上如何取下界。** 对每个 $r$ 区间 $[r_0,r_1]$，从 $(u,c,d)\in[r_0^2,r_1^2]\times[0,r_1]^2$ 开始。用 $c^2+d^2\le u$ 收紧各边。写 $v\le u\le u_+$，$c_0\le c\le c_+$，$d_0\le d\le d_+$，则
$$
 a\in[\sqrt{1-u_+},\sqrt{1-v}],\qquad
 b^2\in[\max(0,v-c_+^2-d_+^2),u_+-c_0^2-d_0^2] .
$$
平方根用 $10^{-8}$ 网格的整数开方从两边包住。其余各步全为分数运算。

1. $t,\|R\|_2$ 只含非负系数，常数绝对值先算出，再取各变量上界。对 (3) 第二项，用 $1.04u-0.58c^2-0.78d^2$ 代入三个平方的和再取上界。
2. 对 $L,P_b,P_c,P_d$ 中各项按符号取端点，$\kappa$ 夹在 $1.06066,1.06067$ 之间。$P_b$ 的下界乘 $b^2$ 区间时取两端较小值。$W$ 对 $a$ 递增、对 $c$ 不增，前者用 $a^3>g/4$，所以 $|W|$ 的上界可取四角的最大值。
3. 对 $c,d$ 分别保留 $A x^2-Zx$ 形式。$A$ 用下界，$Z\ge0$ 用上界。$A\le0$ 时最小值在右端，$A>0$ 时把顶点截到区间内。若总下界不超过 $1/1000$，就对一个坐标二等分，两个闭子盒都要通过。没有按盒的大小直接接受的分支。

在此目录执行 `python -B fourier.py` 即可。最后五列的意义依次为参数表行号、$\mu$、节点、叶盒与最大深度。

| 行 | $\mu$ | 节点 | 叶盒 | 深度 |
|---:|---:|---:|---:|---:|
| 1 | $287/100$ | 843 | 422 | 20 |
| 1 | $4$ | 63 | 32 | 7 |
| 2 | $287/100$ | 99 | 50 | 10 |
| 2 | $4$ | 295 | 148 | 11 |
| 3 | $287/100$ | 145 | 73 | 10 |
| 3 | $4$ | 1913 | 957 | 16 |

[Lean 文件](Lean/README.md)检查了端点归约、二次项消去、部分系数恒等式和最终的耗散推论。傅里叶展开、闭合估计和覆盖全部盒的有限检查尚未由 Lean 内核验证。

## 7　对普遍长度问题的一个无条件区间

设一条光滑全局自由弹性流在某一时刻满足 $U\le16\pi^2$。那么
$$
                     L(t)=O\big((1+t)^{1/4}\big).
$$
这比所问的普遍上界少一个对数，但假设限制在第三能级以内。这里对任意转数和任意自交都成立。

证明时从满足能量限制的时刻重新起算。转数非零时，若曲率为常数就是圆的覆盖，直接成立。其余情形由[一转定理](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/OneTurn/Proof.md)的严格耗散可知 $U$ 不能向上越过 $16\pi^2$。转数为零时，在 $\mu>2.87$ 且 $r\ge0.138$ 期间同样不能向上越过。若有一次 $\mu\le2.87$ 或者在该能量带内有一次 $r<0.138$，由第 1、2 节引用的旧结论，从该次起就有四次根长度界。

只剩 $U$ 始终有界的情形。令 $E=\tfrac12\int k_{\rm phys}^2\,ds$ 为物理弯曲能。由 $L_t^2\le2E(-E_t)$，对 $L(t)>2L(0)$ 取最后一次 $L(s)=L(t)/2$，得
$$
 L(t)/2\le\sqrt{t}\,E(s)=\sqrt t\, U(s)/L(t).
$$
这给出所需上界。此时 $\int_0^\infty(2\pi/L)^4dt=\infty$，因此零转数解若一直留在耗散定理的范围内，$\mu$ 将以每单位归一化时间至少 $1/500$ 的速度下降，产生矛盾。故它还必定进入旧结论的适用范围。这里没有把高能轨道会进入该范围当作已知。
