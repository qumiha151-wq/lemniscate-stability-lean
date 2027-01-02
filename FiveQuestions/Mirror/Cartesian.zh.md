# 圆心附近的长周期，保留两个直角坐标

[长周期的谐波估计](LongHarmonic.zh.md) · [几何分类](LongReturns.zh.md) · [复相位线的坐标](Shifted.zh.md) · [圆盘正规形](DiskReturns.zh.md)

固定 $l=\sqrt\epsilon,\ \epsilon=n/(mP),\ (m,n)=1$，要求
$$
                     \epsilon\log(2n)\le c_0,\qquad \epsilon\downarrow0 .     \tag{1}
$$
本篇在[圆端点稿第 1 节](CircleEdge.zh.md)的圆盘坐标中证明，在固定的充分小半径内，**所有正半径都只有两条对称的支撑返回**。两者的沿曲线返回谱在商去一维后，一条双曲、一条椭圆。$n=1$ 已证，故可取 $n\ge2$。

写 $K=m/n,\ \Delta=1/K,\ \omega_1=2\pi n/m$，并使用[复相位线稿 (6) 至 (9)](Shifted.zh.md)的 $g(R),J(E,R)$、上侧时钟、$e^c,j^c,s^c,E_0(R)$。本文不使用该稿依赖 $n\epsilon$ 小的首项比较。记
$$
       \mathcal E=O(e^{-c_1/\epsilon}),\quad
       \mathcal E_m=O(e^{-c_2m}),\quad
       \mathcal B=O_\eta(e^{\eta m}).
$$
这里 $\mathcal B$ 只表示正上界，$\eta>0$ 可预先指定得任意小，再选择 $c_0$。确实
$$
              n\log(n+\epsilon^{-1})/m\le P c_0+o(1).
$$
多项式指 $n+\epsilon^{-1}$ 的固定次幂。以下先固定解析域、两条相位线及用到的有限次缩域，得到 $\mathcal E,\mathcal E_m$ 的正指数率。再选 $\eta$ 及 $c_0$，使有限个 $\mathcal B$ 因子乘入 $\mathcal E_m$、固定次幂乘入 $\mathcal E$ 时仍保留正指数率。允许将这些正指数率减小。特别要留意，$e^{Cn}$ 一般不能乘进 $\mathcal E$，却可以乘进 $\mathcal E_m$。这正是保留直角坐标的原因。

## 1　两种投影共用的解析函数

将圆盘变量及其共轭独立复化，写作 $z_\pm$。给定两个小复数 $Z_\pm$，记 $R=Z_+Z_-$。在 $m$ 个快截面上使用转动坐标
$$
          z_{\pm,j}= e^{\pm i j\omega_1} U_{\pm,j},\qquad
                    0\le j<m .
$$
给定平均 $U_{\pm,j}$ 为 $Z_\pm$，能量 $E_j$ 的平均为 $E$。引入两个公共增量 $\lambda_\pm$，要求真实的一步把
$$
  (U_{+,j}-\lambda_+/2,\ U_{-,j}-\lambda_-/2,\ E_j)
              \longmapsto
  (U_{+,j+1}+\lambda_+/2,\ U_{-,j+1}+\lambda_-/2,\ E_{j+1})            \tag{2}
$$
送到所示的输出，两端用各自站点的转动坐标。能量行不加增量，用真实旋转参数 $b$ 作未知。$\lambda_\pm=0$ 时是支撑返回。由使用转动坐标可知，最短性仍按[圆盘稿第 5 节](DiskReturns.zh.md)判定。

### 求解与一致域

在 $|Z_\pm|\le s_1$、$|E-E_0(R)|\le(n+\epsilon^{-1})^{-C}$ 上，取 $s_1>0$ 充分小而固定，$C$ 充分大，(2) 有唯一近旁解。它全纯，固定阶导数至多多项式。$b=0$ 的圆盘正规形中，若去掉 $\mathcal E$ 余项，在 $E=E_0$ 恰好为常值列，$\lambda_\pm=b=0$。真实解在该处的差连同固定阶导数（与相同方程去掉 $b=0$ 的余项后所得解比较）为 $\mathcal E$。

为核对可逆性，在主常值列处，能量行先平均求 $b$，再求零平均能量。关于 $b$ 的平均导数除以 $\epsilon$ 离零有固定距离，这在原点成立，在小复域由连续性成立。余下两行的主矩阵是前向差分减去一个常剪切。剪切为
$$
       W\longmapsto (iZ_+,-iZ_-)\,\Omega_R(Z_- W_++Z_+ W_-).
$$
其平方为零，且它与差分交换。取平均求两公共增量时，输入的 $-\lambda/2$ 只额外给半个剪切，故可逆。零平均部分用至多两次差分逆，代价至多多项式。全部求解与导数估计随即由小球收缩得到。圆盘正规形的误差量乘多项式仍为 $\mathcal E$。对真实支撑，圆盘定理给出与匀速列指数小的偏差，取两分量平均作标记，故落在此邻域。原极坐标半径很小时也成立，因为原圆盘方程的相对误差指数小。

### 旋转和反演

写 $L_\pm=Z_\mp\lambda_\pm$。循环移标使 $Z_\pm$ 乘 $e^{\pm i\omega_1}$，$\lambda_\pm$ 同变，$L_\pm,b$ 不变。交换正负变量的反演交换 $L_+,L_-$ 并取负号，$b$ 变号。故有一致收敛的展开
$$
 \begin{split}
 L_+ &= i R A(E,R)+\sum_{j\ge1}(Z_-^{jm} C_j(E,R)+Z_+^{jm} D_j(E,R)),\\
 L_- &=-i R A(E,R)-\sum_{j\ge1}(Z_+^{jm} C_j(E,R)+Z_-^{jm} D_j(E,R)),\\
 b   &=\sum_{j\ge1}(Z_-^{jm}-Z_+^{jm}) B_j(E,R).                    \tag{3}
 \end{split}
$$
确实非零角次数必须是 $m$ 的整倍数，$L_+$ 含 $Z_-$，因此 $D_j$ 还被 $R$ 整除。为使用固定双圆盘，先以 $E-E_0(R)$ 为能量变量展开，最后再写回 $E$。在较小的 $|R|\le s_2^2$ 上，对 $C_j,D_j,D_j/R,B_j$ 及其固定阶导数有多项式乘 $s_2^{-jm}$ 的界，$0<s_2<s_1$ 固定。直接对两变量的 Taylor 系数用 Cauchy 估计，再对公共幂次作几何求和可证。实 $E,R$ 时 $A$ 为实，$C_j,D_j,B_j$ 纯虚，因实图表上 $L_-=\overline L_+$ 且 $b$ 实。

令 $P_j=C_j-D_j$。$A(E_0,R)=\mathcal E,\ A_E(E_0,R)=\Omega_E(E_0,R)+\mathcal E$，后者的模至少为常数乘 $\epsilon$。在去掉正规形余项的常值解中 $\lambda_\pm=\pm 2i\tan((\Omega-\omega_1)/2) Z_\pm$，这给出所述两式。故有实解析解 $E_c(R)=E_0(R)+\mathcal E$ 使 $A=0$，在小复域全纯。记
$$
             P(R)=P_1(E_c(R),R),\qquad B(R)=B_1(E_c(R),R).           \tag{4}
$$
$P(R)$ 在本文不表示振子周期。

## 2　两条相位线

**实相位线。** $Z_\pm=r e^{\pm ix},\ R=r^2$。用 $(L_+-L_-)/(2iR)=0$ 解能量，此式与 $A=0$ 相差 $O(\mathrm{poly}\,(r/s_2)^m/r^2)$，包括对 $\xi=mx$ 的固定阶导数（可缩小 $s_2$）。解出 $E$ 后，剩余两项为
$$
       \binom{L_++L_-}{b}
          = r^m\binom{P(R)}{B(R)}(e^{-i\xi}-e^{i\xi})
                       +O\big(\mathrm{poly}\,(r/s_2)^{2m}/r^2\big).   \tag{5}
$$
余项同样控制 $\xi$ 导数。$L_++L_-=0$ 足以给出真实返回，且两行都是实奇函数。式 (3) 是 (5) 在任意小半径上的依据，不必在 $r=0$ 除以极坐标振幅。

**上侧相位线。** 取固定 $\sigma\ll s_2^2$，再取固定的 $|R|\le R_0\ll\sigma^2$，用
$$
              Z_-=\sigma e^{-i\theta},\qquad Z_+=R/Z_- .
$$
在 $\theta$ 的固定小复邻域内解 $\lambda_-/Z_-=0$。按 (3) 这等价于 $L_-/R=0$ 的解析延拓，因 $Z_+^m/R$ 及 $D_j/R$ 在此正则。能量解与 $E_c(R)$ 相差 $O(\mathrm{poly}\,(2\sigma/s_2)^m)$。剩余两项满足
$$
 \begin{split}
       \mathcal D&=Z_-\lambda_+=L_++L_-,\\
       \binom{\mathcal D}{b}
                  &=\sigma^m e^{-im\theta}\binom{P(R)}{B(R)}
                         +O\big(\mathrm{poly}\,(2\sigma/s_2)^{2m}\big)
                         +O\big(\mathrm{poly}\,(2R_0/(\sigma s_2))^m\big).
 \end{split}                                                         \tag{6}
$$
这里两个 $O$ 项分别记高阶与反向首频，控制固定小复带。取小 $\sigma$，再减小 $R_0$，可以使两者除以
$$
             T_0(R)=(\sigma g(R))^m
$$
后都是 $\mathcal E_m$。同样，(5) 的余项对所有 $0<r^2\le R_0$ 除以 $(r g(R))^m$ 后是 $\mathcal E_m$。在 (6) 的一条线上 $\lambda_+,b$ 自身在整个小复带也为 $\mathcal E_m$，仅凭 $s_2^{-m}$ 的粗界即可。设
$$
              P^o=P/g^m,\qquad B^o=B/g^m .
$$
这两个全纯函数暂时只知有 $e^{C m}$ 的上界。目标是在实 $0\le R\le R_0'$ 证明两者的模均至少为 $e^{-\eta m}$，同时 $|B^o/P^o|\asymp l K$，其中 $0<R_0'<R_0$。

## 3　怎样使标记的变化小于任意普通指数误差

在 (6) 的解上取 $n$ 段，切点为整数 $h_i$，$h_0=0,h_n=m$ 且 $|h_i-iK|\le1$。极长周期时不能将所有段一律取相同的最近整数步。记 $s(\theta,R)$ 为上侧精确时钟在各段输入处减去 $(h_i\Delta-i)$ 后的平均，$j(\theta,R)$ 为角动量图表读数的平均。各输入取 (2) 的真实输入，即已经减去半个增量。由[复相位线稿 (8)](Shifted.zh.md)，
$$
 \begin{split}
    s(\theta,R)&=s^c(E_0,R)+\theta/(2\pi)+\mathcal E,\\
    j(\theta,R)&=j^c(E_0,R)+\mathcal E .                              \tag{7}
 \end{split}
$$
在这两式中，$\mathcal E$ 是允许有固定阶导数的界。但 $j$ 的变化要用更小的误差。

**引理。** 在稍小的固定复域中，
$$
       j(\theta,R)=\mathfrak j(R)+\mathcal E_m,\qquad
     \mathfrak j(R)=\tfrac12(j(0,R)+\overline{j(0,\overline R)}).      \tag{8}
$$
$\mathfrak j$ 全纯，在实轴上为实，导数模有固定正下界。

**证明。** 将 $\theta$ 改为 $\theta+2\pi/m$，由互素性在 (2) 中只需循环移标 $a$ 站，$an\equiv1\bmod m$。能量的求解和 $\lambda_-=0$ 保持不变。将平移后的各切点与相应的新切点配对。若 $an=1+pm$，则 $a=pK+1/n$。故 $h_i+a$ 与 $h_{i+p}$ 的差至多三步，采用周期延拓 $h_{i+n}=h_i+m$。这几步都在同一精确图表内。真实快步精确保持 $j$，每次加减的拼接只有 $\mathcal E_m$，因此
$$
                 j(\theta+2\pi/m,R)-j(\theta,R)=\mathcal E_m .
$$
该式在 $\theta$ 的固定小复邻域内有效。使用[复相位线稿 (8)](Shifted.zh.md)的差商估计，这次步长为 $2\pi/m$，每次缩小厚度 $C/m$，可作固定正数乘 $m$ 次，故 $j_\theta=\mathcal E_m$。在 $\theta=0$ 用反线性反演，换 $R$ 为 $\overline R$ 并对结果共轭。$\lambda_-=0$ 保持，原来每一步的输入换为反演的输出，两者相差 $\mathcal E_m$。反向编号后的切点与所选切点仍只差有界步。于是 $j(0,R)-\overline{j(0,\overline R)}=\mathcal E_m$。最后的导数结论来自 (7) 及 $J(e_*,R)$ 的导数。证毕。

### 与半周响应比较

固定 $s,j$，仍用[复相位线稿第 5 节](Shifted.zh.md)的半周拼接，输出 $\Lambda_0(s,j),b_0(s,j)$ 指没有 (2) 的拼接时的读数。其标记 $j$ 是半周输入平均加半个 $\Lambda$。以下右边 $\mathcal D,b$ 取 (6) 的解。对 $\theta=0,\pi/m$ 有
$$
 \begin{split}
  \Lambda_0(s(\theta,R),j(\theta,R))&=-K(U+\mathcal E)\,\mathcal D ,\\
  b_0(s(\theta,R),j(\theta,R))&=b-K(V+\mathcal E)\,\mathcal D ,\\
  V&=\partial_R e^c(E_0,R)/H_e,\qquad
           U=-\partial_R j^c(E_0,R)+H_j V .                          \tag{9}
 \end{split}
$$
这里 $H_e,H_j$ 是在 $b=0$ 处两作用量的单段平均增量对 $b$ 的偏导，如该稿 (14)。$|H_e|$ 与 $|U|$ 离零有固定距离，$V=O(\epsilon^2)$。与半径拼接相比，两个偏导前都没有系数二。

具体地，固定该组 $Z_\pm$ 及各段的首站编号，把 (2) 看成每个快步后从正坐标减去 $e^{i(j+1)\omega_1}\mathcal D/Z_-$，负坐标与能量不变。$\mathcal D$ 为零时各段回到同一半周系统。对 $\mathcal D$ 求导，每个快步带来的乘积 $R$ 变化为 $-1+\mathcal E$，能量变化为零。因为负分量在转动坐标中为 $Z_-+\mathcal E$ 且 $|Z_-|$ 有固定正下界。用 (7) 及圆盘正规形传递到段末，精确图表的 $e,j$ 行贡献分别为 $-k_i\partial_R e^c,-k_i\partial_R j^c$ 加 $\mathcal E$，$k_i=h_{i+1}-h_i$。平均时钟和平均作用量保持指定值。各输入变分只乘两行动量增量的指数小导数，能量平均行先给出 $\partial_{\mathcal D} b=K V+\mathcal E$，角动量行再给出 $\partial_{\mathcal D}\Lambda=K U+\mathcal E$。高阶余项由多项式阶的线性逆及解析半径控制。半周方程在 $\mathcal D=0$ 处的解与 (6) 的段输入都在同一小邻域，这是由于 (7)、(8) 所用的坐标比较分别在每个切点精确到 $\mathcal E$。在 $\mathcal D$ 从零变到 (6) 的值时积分，就得 (9)。在位移为零的真实半周系统中可以更改段长 $k_i$，因为多出或少去的快步均为精确平移。

## 4　比较均值时必须用的精度

把 $\Lambda_0,b_0$ 在 $s$ 中的常数项写成一列 $C(j)$。两者只含 $2\pi m s$ 的整数谐波。对 $j$ 在 $\mathfrak j(R)$ 的固定小邻域，$C$ 全纯有界。以下在两个读数 $\theta=0,\pi/m$ 上比较，记 $\xi=m\theta$。有
$$
 \frac1{T_0(R)}
  \binom{\Lambda_0}{b_0}(s(\theta,R),j(\theta,R))
         =\frac{C(j(\theta,R))}{T_0(R)}
                    +e^{-i\xi} \mathbf L(\theta,R)+\mathcal E_m .     \tag{10}
$$
$\mathbf L$ 来自准确的正首频，包含相位因子 $e^{-2\pi i m(s-\theta/(2\pi))}$。其模在固定小复域至多 $\mathcal B$。对实 $R$，记 $\mathbf L_*=(L_1,L_2)$ 为使用标记 $\mathfrak j(R)$ 和相位偏移 $s^c(E_0,R)$ 算出的同一首频，则
$$
 \begin{gathered}
              |L_1|\ge e^{-\eta m},\qquad |L_2|\asymp l|L_1|,\\
              \mathbf L(\theta,R)
                   =(1+\mathcal E)\mathbf L_*+\mathcal E_m .         \tag{11}
 \end{gathered}
$$

**核对。** 上侧基点因子 $\mu_-=\exp(i\kappa S_m/\epsilon)$ 满足
$$
       \left|\frac{\mu_-^n e^{-2\pi i m s^c(E_0,R)}}{T_0(R)}\right|
                                    =\exp(O(n\epsilon)).
$$
由[复相位线稿 (6) 至 (9)](Shifted.zh.md)及 (7)，$S_m$ 的变化相对于 $E=e_*,j=J(e_*,R)$ 的值至多 $O(\epsilon^2)$。现在上式右侧不用有界，只需其对数为 $o(m)$。上、下因子的独立双圆盘有多项式小的解析半径。直接用 Cauchy 估计，正首频除以 $T_0$ 的代价至多再花 $\exp(O(n\log(n+\epsilon^{-1})))=\mathcal B$。负首频由移线时所选下沿比上侧更远而额外获得 $e^{-c n/\epsilon}$。其余谐波来自总次数至少 $2n$，也额外获得这一因子，均为 $\mathcal E_m$。基点参数可变动 $O(1/m)$ 仍有相同的归一化界，故首频对标记的导数也至多 $\mathcal B$。实标记上的下界及比值用[长周期稿 (18)](LongHarmonic.zh.md)，其中 $H_n$ 在 $8^{1-n}$ 与 $(C n^2)^n$ 之间。由 (8) 更换标记的误差为 $\mathcal E_m$；由 (7) 更换时钟的作用只是乘 $1+\mathcal E$。这就给出 (10)、(11)。

**均值的消除。** 不能只凭 $j(\theta,R)$ 的误差为 $\mathcal E_m$ 就在 (10) 的第一项换标记，因为 $T_0$ 也指数依赖于 $m$。令
$$
            Y(R)=\frac{C(\mathfrak j(R))}{T_0(R)},\qquad
                  W=(Y,P^o,B^o).
$$
三者在固定复域先都有 $e^{C m}$ 的粗界。对 $\theta=0,\pi/m$，从 $\mathfrak j(R')=j(\theta,R)$ 解出 $R'=R+\mathcal E_m$。在嵌套的两个固定小复圆盘 $D'\Subset D$ 中，
$$
 \sup_{R\in D'}\left|\frac{C(j(\theta,R))}{T_0(R)}-Y(R)\right|
                   \le C_{D',D}\,e^{-c_3m}\sup_{D}|Y| .             \tag{12}
$$
这是对 $Y$ 的 Cauchy 估计和 $T_0(R')/T_0(R)=1+\mathcal E_m$。$c_3>0$ 可在所有固定内盘上统一取值。

用 (6)、(9)、(10)，右端分别有
$$
    e^{-i\xi}\binom{-K(U+\mathcal E)P^o}
                           {B^o-K(V+\mathcal E)P^o}+\mathcal E_m .
$$
两个 $\xi$ 处先相减，再用任一式。因 $|U|$ 有正下界，三角消元矩阵的逆至多多项式，$\mathcal E$ 的系数扰动不影响可逆性。由 (12) 得
$$
         \sup_{D'}|W|\le \mathcal B+
                        C'_{D',D}e^{-c_3 m/2}\sup_D |W| .
$$
预取有限个嵌套圆盘，次数大于 $2(C+1)/c_3$，从 $e^{C m}$ 粗界迭代，故在固定小内盘上 $|W|\le\mathcal B$。这样 (12) 的误差终于为 $\mathcal E_m$。

在实 $R$ 上再相减，用 (11) 得
$$
 \begin{split}
   -K(U+\mathcal E)P^o&=(1+\mathcal E)L_1+\mathcal E_m,\\
   B^o-K(V+\mathcal E)P^o&=(1+\mathcal E)L_2+\mathcal E_m .
 \end{split}                                                          \tag{13}
$$
因为 $V=O(\epsilon^2)$，$K V P^o$ 比 $l|L_1|$ 小。于是 $|P^o|,|B^o|\ge e^{-\eta m}$ 且 $|B^o/P^o|\asymp l K$。这里用 $\mathcal E$ 乘的是实际首频，绝对余项用的是 $\mathcal E_m$，两者没有混用。

## 5　实半径的零点

现在回到 (5)。由 (13)，两项的正弦振幅在除以 $(r g(R))^m$ 后都大于 $e^{-\eta m}$，余项及其 $\xi$ 导数则为 $\mathcal E_m$。故两列在 $0<r^2\le R'_0$ 上只有 $mx=0,\pi$ 两个简单零点，且均为对称返回。设
$$
                  D_*=(L_++L_-)/(2r^2).
$$
所解的角度方程使 $\lambda_\pm=Z_\pm D_*$。在两处有
$$
                 |b_x|\asymp l^{-1}r^2 |(D_*)_x|
$$
且 $b_x$ 异号。

**和圆盘参数的关系。** 若在[圆盘稿 (10)](DiskReturns.zh.md)的解图上 $D=0$，上式中的 $Z_\pm$ 就是共转坐标的平均。原半径 $r_{\rm old}$ 与 $|Z_+|$ 之比为 $1+\mathcal E$，原相位和新相位之差为 $\mathcal E$。确实原解的相对半径和相位偏差在固定小复域连同固定阶导数均指数小。平均时先取出 $r_{\rm old} e^{i x_{\rm old}}$，剩下 $(1+v_j)e^{i\sigma_j}$ 的平均，即 $1+\mathcal E$，可在零点延拓。反过来 (2) 的真实返回落入原圆盘解图，因为相对偏差指数小。这最后一条也可直接由 (2)、(3) 的解析性得到。在 $E_c(R)$ 及 $\lambda=0$ 的真实根上，$u$ 的未缩放偏差为 $O(r\mathcal E)$，这里 $u$ 表示 $U_{\pm,j}-Z_\pm$；在原点恰好为零，用导数上界即可。角度式使能量的额外变化至多 $O(\mathrm{poly}\,(r/s_2)^m/r^2)=O(r\mathcal E)$。在原圆盘方程中因此所有候选均在唯一性小球内。镜面等价于相位为两个对称值之一，在两种标记中可分别直接用循环移标和反演核对。

**横向谱。** 沿两条对称支 $D_*=0$。按[圆端点稿 (13)、(14)](CircleEdge.zh.md)微分 $m$ 步返回。在本篇的参数中，拼接项是
$$
                 r(D_*)_x\sum_{j=0}^{m-1} H_j e_{3,j}
$$
（此处 $H_j$ 表示从第 $j$ 步输出传到终点的矩阵）。在极坐标 $(x,E,r)$ 中 $e_{3,j}=(\mathcal E/r,0,1+\mathcal E)$，因为实际径向与参考径向相差指数小的角度。与原稿的纯径向相比，新加的相位分量不会改变该稿 (14) 的界。具体地，在 $b=0$ 时，两作用量对角度的每步导数分别为 $r^3\mathcal E$，角度对角度的导数为 $1+r^2\mathcal E$。传递后的能量和半径误差至多 $r^2\mathcal E$，而该稿的第二商坐标对第一分量的系数为 $O(r^2\mathcal E)$。后一个 $r^2$ 可由圆心二阶整理直接核对如下。

在 $b=0$ 的圆盘映射中，能量和直角坐标的余项从三次才开始，故在 (2) 的解上，能量沿列的非常数部分和共转坐标的偏差均为 $r^3\mathcal E$。这里先取 $\lambda=b=0$ 的真实返回，用 $E$ 的平均及 $\Omega(E,R)-\omega_1$ 的平均旋转项。后者在零平均投影中是常量，非线性差分由同一线性逆吸收。对称点上也可直接在 (2) 的解图中取导数，$A=0$ 处常值列由三次余项扰动，(5) 的角度消元、$b$ 与 $D_*$ 的导数误差可乘任一固定的 $r$ 低次幂。更明确地，在 $E_0(R)$ 处残量为 $r^3\mathcal E$，故 $A(E_0,R)=O(R\mathcal E)$，$E_c-E_0=O(R\mathcal E)$。沿实角解图，$E-E_0=O(R\mathcal E)$，单步主旋转偏差乘半径为 $r^3\mathcal E$。用固定小复域的 Taylor 界，求 $x$ 导数保留阶数，求 $r$ 导数降低一阶。因此输入的 $x$ 切向量在 $(x,E,r)$ 中为 $(1+\mathcal E,r^3\mathcal E,r^3\mathcal E)$，径向切向量为 $(\mathcal E,O(\epsilon^2 r),1+\mathcal E)$。消去径向切向量后的第二坐标泛函对第一分量的系数甚至为 $r^3\mathcal E$。这也核对了除以 $r$ 时的幂次。

因此该稿的行列式符号论证仍成立。所有多项式损失均可吸收进指数余项。两张支撑的返回在商去沿半径的一维后行列式为一，迹一张大于二，另一张严格介于负二和二之间。这里仍只论沿曲线的返回，不推断弹性流的时间稳定性。

[长周期的几何结论](LongReturns.zh.md)
