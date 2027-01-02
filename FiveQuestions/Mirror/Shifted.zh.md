# 用一条复相位线处理全部偏心率

[长周期反射与精确张数](LongReturns.zh.md)将条件放宽到 $\epsilon\log(2n)$ 充分小。它用[非负系数与实投影](LongHarmonic.zh.md)和[圆心处的直角坐标](Cartesian.zh.md)统一控制所有正半径。整数 $j=qn-2N$ 同时决定[整张图趋于椭圆还是圆环](ShiftGeometry.zh.md)。

[二次范围的三图形定理](Quadratic.zh.md) · [正系数估计](Coefficients.zh.md) · [圆盘坐标](DiskReturns.zh.md) · [原圆端点证明](CircleEdge.zh.md)

设最短支撑中有 $2m$ 个拐点，圆盘转数为 $n$，$\gcd(m,n)=1$。写
$$
 \epsilon=n/(mP),\quad l=\sqrt\epsilon,\quad
 \Delta=P\epsilon=n/m,\quad K=m/n,\quad
 e_* = 2\omega/\pi,\quad p(e)=\pi e/(2\omega).
$$
圆盘解图上的半径、相位、径向余量及旋转参数依次为 $r,x,D,b$，其中 $b$ 用未缩放的值。圆心本身表示短支。

**定理。** 任给 $0<r_+<1$。在 $0<r\le r_+$，若 $m/n$ 充分大，且
$$
                       n\epsilon\le c_0,                            \tag{1}
$$
$c_0$ 为充分小的固定正数，则[圆端点定理](CircleEdge.zh.md)的三个结论全部成立。即每个半径有且只有两条支撑返回，均有镜面、$b=0$，一条横向双曲，另一条横向椭圆。每个给定实转角至多四张，两支各自至多有一个临界点，若有则为非退化极小点。这里的条件为 $m\ge C n^2$。

于是对每个固定 $d>0$，$\min|S|\ge d A^2$、$A$ 充分大、一段最短支撑的转数 $N/q\le c_d A^2$ 时，所有原始闭合图形均有镜面。也不存在完全处在这个范围的非平凡连续闭合族。确实，由[全周期估计](../Catalogue/Envelope.zh.md)先有 $m=O_d(A^4)$，非短支再由[圆盘定理](DiskReturns.zh.md)得 $m/n\asymp_d A^2,\ n\sim 2N/q$。这保证 (1)。短支的标号单独处理，其余标号 $(m,n,N,q)$ 各只有有限张，故所有图形至多可数，度量空间中的可数连通子集是单点。$q$ 是整圈中支撑重复数，这里没有限制它。

证明分两步。先将实圆盘的误差除以准确消失的因子，得两个解析系数。再在复相位平移后，从单侧计算这两个系数。平移后的上临界点留在固定距离，圆心处仍能用反演确定相位。在两个图表之间只要求绝对误差指数小，但**必须在除去共振尺度以后**才使用这个误差。

以下写 $\mathcal E$ 为 $O(e^{-c_1/\epsilon})$，$c_1>0$ 允许减小，所有 $m,n,\epsilon^{-1}$ 的固定次幂均可吸收。出现 $e^{C n}\mathcal E$ 时取 (1) 的 $c_0$ 足够小方可吸收。常数先按固定复域选好。$n=1$ 已由圆端点定理覆盖，下文设 $n\ge2$。

## 1　两个实圆盘系数的上界

写
$$
 R=r^2,\quad g(R)=\frac{\exp\sqrt{1-R}}{1+\sqrt{1-R}},\qquad
 J(E,R)=\frac{\sqrt{3\gamma}}{2} E\sqrt{1-R},\qquad
                  W_n=A_n l^{-n},
$$
其中 $A_n$ 为[系数稿第 1 节](Coefficients.zh.md)的正比较系数。这里 $g$ 的自变量为半径平方。令 $[u]_{-1}$ 为 $u$ 在 $\xi=mx$ 中 $e^{-i\xi}$ 的系数。在靠近零的固定复圆盘定义
$$
       P_D(r)=\frac{R[D]_{-1}}{(r g(R))^m W_n},\qquad
       P_b(r)=\frac{[b]_{-1}}{(r g(R))^m W_n}.                      \tag{2}
$$
由[圆端点稿 (2)](CircleEdge.zh.md)，分子都被 $r^m$ 解析整除。两函数在零点全纯。稍后选定小常数 $\sigma$ 和更小的 $\rho$。先记录在 $\rho/2\le |r|\le2\rho$ 上的估计
$$
 \frac{(R D,b)}{(r g(R))^m W_n}
              =(P_D,P_b)(e^{-i\xi}-e^{i\xi})+\mathcal E,\qquad
               |P_D|+|P_b|\le \epsilon^{-C}e^{C n}.                 \tag{3}
$$
余项对实 $\xi$ 控制到一阶导数，且在 $|r|\le\rho$ 内仍成立。

**上界的证明。** 使用圆端点稿第 2 节的有限个复环带图表。该处 (5) 的均值解、两侧临界值和第 3 节的两种拼接都仍可用。原来用 $n l$ 小的地方是该稿 (8)、(9) 的首项相对近似，这里不调用那两式。只用下列上界。

* 在[系数稿 (11)、(12)](Coefficients.zh.md)中不要求反演，复参数的单侧系数有完全相同的上界。上侧 $S$ 与 $p-S$ 分别给两侧的指数，另一侧的 (7) 只需把 $-2\kappa(r-r_m)$ 换成两个有界解析函数之差乘固定常数，于基点为零。两侧基点因子的模比至多 $e^{C\epsilon}$。所以上侧第 $n$ 次谐波的模，按该稿 (12)、(14) 的求和方法，至多为
$$
                \epsilon^{-C} e^{C n}W_n |\mu_-|^n .
$$
这里 $\mu_-=\exp(i\kappa S_m/\epsilon)$。由圆端点稿 (3)、(5)，$|\mu_-|^n=|r g(R)|^m e^{O(n\epsilon)}$。其余更高谐波用固定幂解析半径。该处两公共量是全纯反演下的奇函数，正首频由负首频确定，常数频为零。
* 在圆端点稿第 3 节的拼接中，$s$ 偏离参考相位 $O(\epsilon^2)$，乘 $2\pi m$ 后为 $O(n\epsilon)$。走 $n$ 段时可用前 $n-1$ 段各 $k$ 步、末段调整的办法，$k$ 为最近于 $K$ 的整数。图表位置总偏差为 $O(n\Delta)$，(1) 保证都在局部图表内。也可选各段步数使累积取整误差至多一步。该稿 (11) 的线性响应在所选固定环带上可逆，因 $r$ 离零有固定距离。这将同一上界传给 $D,b$。至此仅得到 (3) 第二式及整个左端的同样上界。

要单独控制其余谐波，使用圆盘解图本身。复化的两圆盘变量独立，初始值为 $r e^{ix},r e^{-ix}$。取固定小 $\sigma_1$，在 $|r|$ 属于上述环带且两变量的模均小于 $\sigma_1$ 时，[圆盘稿 (10)](DiskReturns.zh.md)的隐函数证明仍给出有界解，且 $D,b$ 为 $\mathcal E$。确实，主旋转列留在小复双圆盘，两个分量均离零有固定距离，极坐标的局部导数有固定界。能量对 $b$ 的导数在复原点附近除以 $\epsilon$ 后实部仍有负上界。故求解零均值差分及均值行的次序不变，按唯一性拼合为关于 $x$ 的全纯函数。对相位在水平带上移线，次数 $j$ 的谐波至多为 $C(|r|/\sigma_1)^{m|j|}$，必要时略缩小 $\sigma_1$。取 $2\rho$ 充分小，则 $|j|\ge2$ 的和除以 $|r g(R)|^m W_n$ 连同一阶导数是 $\mathcal E$，这里 $W_n\ge4^{1-n}l^{-n}$。奇性给出 (3)。由整除性和最大模原理，对实 $\xi$ 及其一阶导数，误差界传到 $|r|\le\rho$。两个 $P$ 的模上界也传入，且在 $|r|=\rho$ 附近一阶导数有同样上界。

## 2　上侧的固定图表

选 $\sigma\ll \sigma_1^2$，再取 $2\rho\ll\sigma$，均为固定的正数。用复相位
$$
       x=\frac{\xi}{m}+i\log(\sigma/r),\qquad
       z_-= \sigma e^{-i\theta},\quad z_+= (R/\sigma)e^{i\theta},
                    \qquad \theta=\xi/m                               \tag{4}
$$
标记第零站的参考值。$z_+$ 和 $z_-$ 为圆盘坐标及其共轭的独立复化。只在固定环带上对真实解用 (4)，故不要求在 $r=0$ 取对数。但右边两坐标允许 $R=0$。由第 1 节的谐波界，在 $|r|=\rho$ 的固定小邻域上有
$$
 \frac{(R D,b)(\xi/m+i\log(\sigma/r),r)}{(\sigma g(R))^m W_n}
                         =(P_D,P_b)e^{-i\xi}+\mathcal E .              \tag{5}
$$
事实上负高频的界用 $(\sigma/\sigma_1)^{2m}$，正频更小，正首频相对负首频多 $(r/\sigma)^{2m}$。下面通过计算 (5) 的右边，得到 (3) 在每个实半径上的下界。

### 为什么临界点不再移向无穷

在未修正圆盘上，取平均时间 $H=p(e)\theta/(2\pi)$。$R_e=1-4j^2/(3\gamma e^2)$。上临界值是
$$
      S(e,j)=\frac{p(e)}2+
             \frac{i p(e)}{2\pi}\log\frac{1}{\sigma g(R_e)} .          \tag{6}
$$
它在 $R_e=0$ 正则。为直接核对，令 $v$ 为圆端点稿 (3) 前的偏心角，把 $w_0=\sqrt{R_e}\,e^{-iv}$ 当作新未知量。则
$$
       z_-=w_0\exp\big((w_0-R_e/w_0)/2\big),\qquad
       w=\frac e2\left(1+\frac{w_0+R_e/w_0}{2}\right).               \tag{7}
$$
第一式来自 $v+\sqrt{R_e}\sin v$。临界点为 $w_0=-1-\sqrt{1-R_e}$，值为 $-1/g(R_e)$。$R_e=0$ 时映射为 $w_0 e^{w_0/2}$，取从零出发的逆支，在 $|z_-|<2/\mathrm e$ 正则，在边界只有负实临界值。可由 $|w_0|=2$ 上的最小模和 Rouché 定理得到，边界其余点由简单根延拓。靠近该临界值是简单平方根。删去临界点的固定小邻域，在水平相位从基点到下一基点、从固定下沿到上临界高度的闭区域，逆支的 $w_0$ 离零有正距离。故可对 $R_e$ 作一致小复扰动，再接回平方根图表。沿两端的竖线还可略增高度。这给出 (6) 所需的整个正则外区。

在上临界截面，仍有圆端点稿中 $Y_+=1,\ Y_-=3\gamma e,\ P_-=-2ij$ 的局部规范及横截性。由[通过估计](Passage.zh.md)和[圆端点稿 (4) 至 (6)](CircleEdge.zh.md)的切开、内层、再接回论证，上侧变量 $\exp[-i\kappa(s-S)/\epsilon]$ 具有[系数稿第 2 节](Coefficients.zh.md)的全部单侧输入。尤其 $|A_m|,|B_m|$ 上下一致有界并离零有正距离。这里用 (7) 保证到切面前后都有固定复邻域，内层只使用 $e,j$ 和临界点起算的时间，平移后的临界时间差仍为 $S(e',j')-S(e,j)$。另一侧只需在固定下沿移线，可写成
$y\exp(i\kappa s/\epsilon)$ 的解析函数，$y=e^{-\gamma_2/\epsilon}$，$\gamma_2>0$ 固定。代入未知相位后即为系数稿 (7) 的形式，其中增量换成 $i\kappa(S-S_m)$。所需导数界相同。可把下沿的深度选得超过上临界高度再留固定余量。此时 (7) 中的 $|z_-|$ 仍有固定正下界，只须在选定后再减小 $\rho$。于是 $y$ 比上侧的基点因子的模还小一个 $e^{-c_2/\epsilon}$ 因子。

**此处的反演。** 实坐标的复共轭与原反演复合，在独立变量中将 $z_\pm$ 各换成自身的复共轭，$E\mapsto\overline E,\ b\mapsto-\overline b$，故 $\theta\mapsto-\overline\theta$。上侧图表可选为尊重这个反线性反演的精确平移图表。取[通过稿第 1 节](Passage.zh.md)的两阶修正及局部共轭，然后把图表与它的反演共轭求平均。两者都将快步化为平移，故仍为精确共轭。所得 $s,e,j$ 和 $H_c,E_c,J_c$ 相差 $O(\epsilon^2)$，反演为 $(-\bar s,\bar e,\bar j)$。在这个图表上 $s$ 的真实轴指平移后的实直线，单站映射的值一般是复数。

## 3　精确时钟和圆盘时钟的比较

在 $b=0$ 用[圆端点稿第 1 节](CircleEdge.zh.md)的圆盘正规形 $(E,z_+,z_-)$。在 (4) 的局部邻域，写 $R=z_+z_-$、$z_-=\sigma e^{-i\theta}$。圆盘主映射为 $\theta\mapsto\theta+\Omega(E,R)$，误差 $\mathcal E$。$|\Omega|\asymp\epsilon$。由一次修正的链式法则，精确图表在这些变量中满足
$$
 \begin{split}
  e&=e^c(E,R)+\mathcal E,\qquad
  j=j^c(E,R)+\mathcal E,\\
  s&=s^c(E,R)+\Delta\theta/\Omega(E,R)+\mathcal E,\\
  e^c&=E+O(\epsilon^2),\qquad j^c=J(E,R)+O(\epsilon^2),\qquad
                             s^c=O(\epsilon^2).                     \tag{8}
 \end{split}
$$
上标 $c$ 表示取 $\theta=0$ 的精确读数。实 $E,R$ 时前两者为实数，$s^c$ 为纯虚数。全部误差允许固定次导数。最后一行使用 $z_-\ne0$，在这里的固定邻域中对数是解析函数。一次修正的比较不涉及 $\sqrt R$ 的微分。

为证前两行的指数精度，对 $e,j,s-\Delta\theta/\Omega$ 各自记作 $u$。由精确平移及圆盘正规形，$u(\theta+\Omega)-u(\theta)=\mathcal E$。在缩小厚度 $h=C_0\epsilon$ 的复域上有
$$
      \|u_\theta\|_{\rm small}
            \le \mathcal E+C\epsilon h^{-1}\|u_\theta\|_{\rm large}.
$$
沿线段使用 Taylor 公式，余项用 $u_\theta$ 的 Cauchy 估计即可。取 $C_0$ 大，递推固定正数乘 $1/\epsilon$ 次得所需指数小量。估计不要求 $\Omega$ 为实数。

令 $E_0(R)$ 为 $\Omega(E_0,R)=2\pi\Delta$ 的解，$E_0=e_*+O(\epsilon^2)$，写
$$
        j_*(R)=j^c(E_0(R),R),\qquad s_*(R)=s^c(E_0(R),R).
$$
$j_*'(R)$ 离零有正距离。以 $j_*$ 作为半周方程的平均标记。记 $D=0$ 时该方程的两个输出为 $\Lambda_0(s,j_*)$ 和 $b_0(s,j_*)$，后者为 $\epsilon^2\beta$。在基点（两侧变量置零）
$$
    e_m=e^c(E_0,R)+\mathcal E,\qquad j_m=j_*(R)+\mathcal E,
             \qquad \beta_m,\Lambda_m=\mathcal E .                   \tag{9}
$$
理由如下。在 $b=0$ 上走 $k$ 步，能量和圆盘乘积保持到 $\mathcal E$，末端扣除 $2\pi$ 的角度回到同一图表。由 (8)，两作用量的增量均为 $\mathcal E$，在固定小参数邻域也如此。时钟增量为 $k\Delta-2\pi\Delta/\Omega+\mathcal E$。在 $E_0$ 正好是 $k\Delta-1+\mathcal E$。均值线性化的能量对 $b$ 的导数为
$$
          h=-2\pi J(e_*,R)/(3\omega)+O(\epsilon) .
$$
该主项可由[反射稿 (11)](README.zh.md)的平均积分得到。半周平均是对圆盘角从零到 $2\pi$ 的积分，平移角度不改平均。也可先在固定实正半径上平移积分线再延拓至零。时钟行的能量主元为 $-p'$，$j$ 行用平均约束，故均值逆有多项式界。得到 (9) 及对应的作用量偏导指数界。对 $b=\epsilon^2\beta$ 的有界 $\beta$ 仍有系数稿要求的均值阶数，因从 $b=0$ 移动引起 $O(\epsilon^2)$ 变化，一段共 $O(1/\epsilon)$ 步，每步关于 $b$ 的导数为 $O(\epsilon)$。局部图表在固定复 $\beta$ 域内与两阶修正相差 $O(\epsilon^2)$。

## 4　上侧的首项与一个可能存在的常数项

令 $T_n(R)=(\sigma g(R))^m W_n$。在固定的 $\xi$ 复邻域写
$$
 \begin{pmatrix}\Lambda_0\\ b_0\end{pmatrix}
       (s_*+\xi/(2\pi m),j_*)
       =C_0(R)+ T_n(R)
                    \left[\binom{\mathcal L(R)}{\mathcal B(R)}
                                   e^{-i\xi}+\mathcal E\right].       \tag{10}
$$
$C_0$ 是均值，$\mathcal L,\mathcal B$ 定义为准确的首系数除以 $T_n$。三个量在 $|r|\le2\rho$ 上全纯。满足
$$
 \begin{split}
       |\mathcal L|+|\mathcal B|&\le\epsilon^{-C}e^{Cn}
                                           &&(|r|\le2\rho),\\
       |\mathcal L|&\ge\epsilon^C e^{-Cn},\qquad
       |\mathcal B|\asymp l|\mathcal L| &&(0\le r\le2\rho).
 \end{split}                                                          \tag{11}
$$
不要在 (10) 中先丢掉 $C_0$。反线性反演不能证明这一项为零。

**证明。** 上侧基点因子 $\mu_-=\exp(i\kappa S(e_m,j_m)/\epsilon)$ 满足
$$
          |\mu_-^n e^{-2\pi i m s_*}/(\sigma g(R))^m|
                             =\exp(O(n\epsilon)),                    \tag{12}
$$
由 (6)、(8)、(9) 及 $\kappa n/\epsilon=2\pi m$ 得到。右端上下均由正常数控制。用[系数稿第 3、4 节](Coefficients.zh.md)得复域上的上界，与第 1 节相同。正首频用下沿因子 $y$ 估计。可一开始就使 $y\le|\mu_-|e^{-c_2/\epsilon}$，总次数至少 $n$，故由解析半径直接估计为归一化后的 $\mathcal E$。两个方向的更高谐波也由解析半径估计。平移 $s_*=O(\epsilon^2)$ 在每个基频上只花 $e^{O(n\epsilon)}$，结论对固定略宽的 $\xi$ 带成立。均值之外的归一化函数及其 $\xi$ 导数都有上述模上界。

取实 $R$。独立变量的正向基点因子改用实数 $\mu=|\mu_-|$，相位 $\mu_-/\mu$ 乘入 $A_m,B_m$ 以及高次上侧系数。对实 $s$，第零站在反线性反演下满足
$$
 \sigma_0(-s)=-\overline{\sigma_0(s)},\quad
 e_0(-s)=\overline{e_0(s)},\quad
 j_0(-s)=\overline{j_0(s)+\Lambda_0(s)} .
$$
下标零在这里表示站点。由解图唯一性得到这些式子，反演同时将 $b,\Lambda$ 换成负共轭。因 $j_*$ 为实数，均值约束不变。于是 $1\le h<n$ 的 $\sigma_0$ 系数纯虚，两个作用量系数为实数。基点虚部为 $\mathcal E$，(6) 中 $S-p/2$ 除以 $i$ 后在实参数上为实函数。在[系数稿 (15)](Coefficients.zh.md)中使用它时，基点的 $\mathcal E$ 改变只在误差中再加 $\mathcal E A_h$，由同稿 (11) 及解析函数的逐项乘积界得到。故该稿第 5 节至 (19) 全部成立。$D_*=\lambda\delta^{n-1}H_n$ 的模在 $e^{\pm Cn} A_n$ 之间。由 (19) 的第一式乘 $\epsilon^2$ 得 $b_0$ 首系数，两列的振幅比为 $l$ 乘有正上下界的因子。代入 (12)，即得 (11)。这个论证只用反线性反演固定每次低阶系数的方向，没有对上侧单独假定奇性。

## 5　保持同一个标记再比较首系数

只在 $|r|=\rho$ 及其固定邻域内使用 (4) 的圆盘解。取 $n$ 段，每段步数 $k_i$ 为相邻整数，使前 $i$ 段的总步数与 $iK$ 之差不超过一，末端总数为 $m$。记 $a_i=k_i\Delta-1$。在精确图表中记各段输入，取 $s$ 为输入时钟减去相应累积的 $a_i$ 后的平均，$\widehat j$ 为输入角动量平均。由 (8) 和圆盘解图的指数精度，
$$
       \widehat j=j_*(R)+\mathcal E,\qquad
           s=s_*(R)+\xi/(2\pi m)+\mathcal E .                        \tag{13}
$$
此处没有 $(m\epsilon^2)$ 级的相位误差，因在 $E_0$ 处 $\Delta/\Omega=1/(2\pi)$ 准确成立。真实 $b,D$ 指数小，引起的误差也为 $\mathcal E$。一阶导数界来自略宽复域。$D=0$ 时，每段增量在扣去 $a_i$ 后给出同一半周方程，因为图表把快步精确化为平移，且累积平移模 $\Delta$ 等于 $i(k\Delta-1)$。

### 线性响应

按[圆端点稿第 3 节](CircleEdge.zh.md)的做法，在每个快步输出后把半径再减去 $rD$，不改能量和相位。对固定平均 $s,\widehat j$，半周拼接的输出记为 $\Lambda_D,b_D$。图表本身不随 $D$ 变。真实的圆盘解满足 $\Lambda_D=0,\ b_D=b$。令
$$
 H_e(R)=\partial_b\bar d_e,\qquad H_j(R)=\partial_b\bar d_j
$$
为 $k$ 步均值增量在 $b=0$、$e^c(E_0,R),j_*(R)$ 处的导数。$H_e=h$ 的模有统一正下界，$H_j=O(1)$。定义
$$
 \begin{split}
    V(R)&=2\,\partial_R e^c(E_0,R)/H_e(R),\\
    U(R)&=-2\,\partial_R j^c(E_0,R)+H_j(R)V(R).                      \tag{14}
 \end{split}
$$
偏导均保持 $E$ 不变，先求导再代入 $E_0$。这两个函数在 $|r|\le2\rho$ 上全纯，$V=O(\epsilon^2)$，$U=-2\partial_R J(E_0,R)+O(\epsilon^2)$ 的模有正下界。在固定复环带上有
$$
   \Lambda_0(s,\widehat j)=-K R(U(R)+\mathcal E)D,\qquad
   b_0(s,\widehat j)= b-K R(V(R)+\mathcal E)D .                        \tag{15}
$$

为证 (15)，先固定输入、$b=0$，在 $D=0$ 上微分。圆盘正规形传递能量和半径平方的变分至指数精度，每个拼接对二者的贡献分别为 $0,-2R$ 加 $\mathcal E$，相位变分有多项式界。由 (8)，在 $e,j$ 两行，第 $i$ 段的源项分别为 $-2k_i R\partial_R e^c,-2 k_i R\partial_R j^c$ 加 $\mathcal E$。对时间的微分只乘指数小的系数。对 $b$ 的导数正是 $H_e,H_j$ 加 $\mathcal E$，由精确共轭及正则带的非零频估计得到。两作用量增量对输入作用量的偏导也指数小。解图的线性逆有多项式上界，故取平均后能量行先给 $\partial_D b_D=K R V+\mathcal E$，再由角动量行得 $\partial_D\Lambda_D=K R U+\mathcal E$。这里使用 $\langle k_i\rangle=K$。沿 $D$ 积分到圆盘解用的值，二次导数的多项式界保留同样精度，因为固定环带中所有分量离极坐标的奇点有固定距离，每段 $O(1/\epsilon)$ 步。$D=0$ 处的基点和输入用 (9)、(13) 替换的误差均为 $\mathcal E$。因当前 $R$ 离零有固定距离，得 (15)。

### 消除未知均值

若将 (13) 中的近似标记直接代入 (10)，无法利用 $\mathcal E$ 控制 $C_0(\widehat j)-C_0(j_*)$ 相对于 $T_n$ 的大小。为此在 (13)、(15) 的真实圆盘解中，把半径参数换成 $r'=r'(\xi,r)$，满足
$$
            \widehat j(\xi,r')=j_*(R),\qquad r'=r+\mathcal E .
$$
左边使用 $x=\xi/m+i\log(\sigma/r')$。由 (13) 和 $2r j_*'(R)$ 在环带上的模下界，这样的解存在且唯一。具体可用一阶 Taylor 式，将斜率固定为 $2r j_*'(R)$ 迭代。该换元只在固定环带中使用。

用 (5) 代入 (15) 右边，把 $r'$ 再换回 $r$ 时，**除以 $T_n(R)$ 以后**的误差仍为 $\mathcal E$。这是由于 $T_n((r')^2)/T_n(R)=1+\mathcal E$，$P_D,P_b$ 在环带中的导数有 (3) 的界，$e^{Cn}$ 可吸收。左边用 (10)，只需把 $\xi+2\pi m\mathcal E$ 换成 $\xi$，再用 (11) 的上界。均值 $C_0(R)$ 与 $\xi$ 完全无关。乘 $e^{i\xi}$ 在实周期积分即得
$$
           \mathcal L=-K U P_D+\mathcal E,\qquad
           \mathcal B=P_b-K V P_D+\mathcal E.                        \tag{16}
$$
即使换元后的误差不严格周期，这个固定区间积分的界仍成立。

(16) 两个等式的差都是满圆盘中的全纯函数。由最大模原理，误差从 $|r|=\rho$ 传到 $|r|\le\rho$。因此由 (11)、(14)，实 $0\le r\le\rho$ 时
$$
     |P_D|\asymp|\mathcal L|/K,\qquad
     |P_b|\asymp l|\mathcal L|,\qquad
                |P_b/P_D|\asymp l K\asymp l^{-1}.                   \tag{17}
$$
这里 $K V P_D=O(\epsilon^2|\mathcal L|)$ 小于 $l|\mathcal L|$ 的任意固定正倍数，且 $\epsilon^C e^{-Cn}$ 的下界足以吸收 $\mathcal E$。注意并未断言 $P_D$ 或 $P_b$ 在整个复圆盘中无零点。

## 6　真实零点、谱和角度

由 (3)、(17)，在每个 $0<r\le\rho$ 上，$D,b$ 分别除以自己的首频幅度后等于正弦加 $C^1$ 指数小余量，允许取整体符号。奇性给出两个准确零点 $mx=0,\pi$。用远离零点时正弦的下界和附近余弦的下界即得只有它们，且都是简单零点。在这两个零点有
$$
              |b_x|\asymp l^{-1} r^2 |D_x|                           \tag{18}
$$
且 $b_x$ 异号。

在剩余的固定实环带 $\rho\le r\le r_+$，可直接用[二次范围定理 2](Quadratic.zh.md)的半周方程。这里补充从平均作用量换至圆盘半径的核对。用原实图表和 $x=\xi/m$，在 $0\le\xi\le2\pi$ 上取相同的分段。由 (8) 的证明，在原实图表也有该式，此时用实角度和固定非零半径，$s^c=0$ 由反演得到。故 $2\pi m s=\xi+\mathcal E$，连同一阶导数，$\widehat j=j_*(R)+\mathcal E$。若 $D=0$，必为半周方程的根，故 $2\pi m s$ 是 $\pi$ 的整数倍。它对 $\xi$ 严格递增。圆盘奇性已给出 $0,\pi,2\pi$ 三个参数，故没有其他根。沿两零支 $\Lambda_0,b_0$ 对 $\widehat j$ 的偏导为零。微分 (15) 或圆端点稿 (11)，用[系数稿 (19)、(20)](Coefficients.zh.md)的两侧幅度比较 $|(b_0)_s|\asymp l |(\Lambda_0)_s|$，同样得到简单性、(18) 和 $b_x$ 异号。

最后，[圆端点稿 (13)、(14)](CircleEdge.zh.md)使用的正是 (18) 和两处符号，正规形余项的导数估计允许 $m=O(\epsilon^{-2})$。所以两条支撑返回一条横向双曲，一条横向椭圆。转角的临界点、每个实角的张数及普通根的非退化由[圆盘稿第 6 节](DiskReturns.zh.md)和简单性得到。

(1) 比[原五张上界](FiveShapes.zh.md)所用的支撑范围大。在这个更大范围不能继续用原来的分数间距证明整圈上界为五。每一组支撑整数至多四张仍成立。
