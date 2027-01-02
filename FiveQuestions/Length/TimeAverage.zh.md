# 先累计拐点，再估计转角与长度

[长度问题](README.zh.md) · [固定窗口](Defect.zh.md) · [指数核与长度](Exponential.zh.md) · [瞬时例子](Packets.zh.md)

设平面闭合自由弹性流光滑存在，允许自交与任意转数。从任意正时刻重新取时间零点，记
$$
 \rho=(1+2t)^{1/4},\quad \tau=\log\rho,\quad dx=ds/\rho,\quad
 u=\rho k,\quad f=2u_{xx}+u^3,\quad q=L/\rho,\quad B=\int |u|\,dx .
$$
$Z$ 只计一圈内曲率实际变号的点，不计重数。令
$$
 z_i=\int_i^{i+1} Z(\tau)\,d\tau,\qquad
 b_j=1+\sum_{i=0}^j e^{-c(j-i)}z_i,\qquad
 M_j=1+\sum_{i=0}^j(z_i+z_i^{10/7}) .
$$
这里 $c>0$ 是充分小的绝对常数。对有限时间区间可直接截短最后一段。常数 $C$ 允许依赖初值。

## 结论

每个整数 $j\ge0$ 都有
$$
 \boxed{\quad
 \int_j^{j+1} B\,d\tau\le C M_j,\qquad
 \max_{[j,j+1]}q\le C\big[M_j+
 b_j^{43/30}\log^{2/15}(2+b_j)\big].\quad}                     \tag{1}
$$
因此下列任意一个条件都保证 $L(t)=O(t^{1/4}\log t)$。

* $\sum_{i=0}^j z_i^{10/7}=O(1+j)$，并且 $z_j^{43/30}\log^{2/15}(2+z_j)=O(1+j)$。
* $\sum_{i=0}^j z_i^{43/30}\log^{2/15}(2+z_i)=O(1+j)$。特别地，可以只要求 $\int_0^T Z^{13/9}\,d\tau=O(1+T)$。

第一项控制长期累积，第二项只影响邻近的时间。若 $\int_0^\infty Z\,d\tau<\infty$，则 $L=O(t^{1/4})$。若每个单位段的 $z_j$ 一致有界，[固定窗口定理](Defect.zh.md)的所有等价条件都成立，包括按重数计的全部曲率零点一致有界。下文同时给出证明。

[半圈振荡串](Packets.zh.md)说明直接估计瞬时长度导数需要 $3/2$ 次方。本定理先在时间上取一次积分，随后所用的两个幂次均严格小于 $3/2$。这里使用全部变号数，与[只数相邻大转角的条件](Angular.zh.md)各有适用范围。没有假设任何一条新条件对所有流自动成立。

## 1　第一轮估计与三分之二次方

用 $d=(|u|-1)^2,\ e=(f-u)^2,\ D=\int(d+e)$。为避免混淆，用 $A$ 专指[固定窗口的量](Defect.zh.md)。由该文 (1)、(8) 和[窗口比较 (3)](Entries.zh.md)有
$$
 \int d\le A\le C D,\qquad
 \dot A+c(A+D)\le C\min(A,Z^{3/2}).                            \tag{2}
$$
第二个源项 $A$ 来自混合质量 $\mathcal M\le C A$。幂次不等式
$\min(A,Z^{3/2})\le A^{1/3} Z$ 给出
$$
        (A^{2/3})^{\displaystyle\cdot}+c' A^{2/3}\le C Z
$$
的积分形式。可先对 $(A+\epsilon)^{2/3}$ 计算再令 $\epsilon\downarrow0$。再对原不等式的右边用 $CA$，得到
$$
      \sup_{[j,j+1]} A+\int_j^{j+1}D\le C a_j,\qquad
 a_j=\left((1+A(0)^{2/3})e^{-c j}
                +\sum_{i=0}^j e^{-c(j-i)} z_i\right)^{3/2}.          \tag{3}
$$
取 $c$ 足够小。特别地 $a_{j-1}\le C a_j$。$z_j$ 一致有界时，$\int d$ 一致有界，这就给出有关全部零点的结论。正时间切片的解析性和紧时间区间上的局部计数见[固定窗口定理](Defect.zh.md)。即使允许无穷大的右端，上述局部积分论证也适用。

## 2　应力与变号点共用的计数

写
$$
 S=(u^4+4u_x^2)^{1/2},\qquad |S_x|\le |f|.
$$
对任意充分大的 $h$，
$$
 \begin{aligned}
 \int_{S\ge h}\sqrt S &\le C Z+C h^{-5/2}\int f^2,\\
 \int_{h\le S\le l}u^2&\le C\sqrt l\, Z+C h^{-2}\int f^2
                                      \qquad (l\ge h).             \tag{4}
 \end{aligned}
$$
两行都可把 $\int f^2$ 替换为 $D$。证明沿用[固定窗口第 3 节](Defect.zh.md)中 (10) 之前的振子比较。具体地，在 $S(x)=s_0\ge h$ 处用半径 $C_0/\sqrt{s_0}$ 的区间。若其 $\int f^2<c_0s_0^{5/2}$，则从应力为一的紧的无外力振子轨道出发，放大后的强迫在固定区间上 $L^1$ 足够小，必有严格相反的两种曲率值。用 $e$ 时在方程中多出归一曲率乘 $1/s_0$ 的项，同样成立。否则由区间积分支付。按应力从大到小贪心选不交区间，将交叠中心归到已选区间。归来的中心处应力不超过已选值，归来中心集合长度至多 $4C_0/\sqrt{s_0}$。对第一行每个区间需要常数，对第二行从开始只在 $S\le l$ 的中心选取，每个需要 $C\sqrt{s_0}$。若某个候选区间长于一圈，在实线提升上对连续 $n$ 圈的中心做同一选择，两头各多出有界长度，除以 $n$ 再取极限。由此常数也与周期无关。

## 3　长窗口中的实值转角

对每个 $R\ge R_0$ 取 $\chi(r)=R^{-2}\chi_0(r/R)\ge0$，光滑支撑在 $(R,2R)$，归一化 $\int r\chi=1$。选光滑偶函数 $\psi_R$，满足
$$
 \begin{gathered}
 0\le\psi_R(s)\le \min(|s|,2R^2),\qquad
 \psi_R(s)=0\ (|s|\le 2\pi),\quad \psi_R(s)=|s|\ (3\pi\le|s|\le R^2),\\
 |\psi_R'|+|\psi_R''|\le C .
 \end{gathered}
$$
置 $j(x,r)=\int_x^{x+r}u$，定义 $B_R=\int dx\int\chi(r)\psi_R(j(x,r))\,dr$。字母 $j$ 在这个函数中表示有向转角。关键是
$$
 \boxed{\quad |\dot B_R|\le C(D/R+R^6 Z),\qquad
 0\le B-B_R\le C\big(D/R+R Z+\sqrt{R Z A}\big).\quad}             \tag{5}
$$

由[固定窗口 (3)](Defect.zh.md)，$\dot B_R=\int(Pv+Qf+Wuf)$，其中 $v=uf-1$，有 $|P|\le C R,\ |Q|\le C/R^2,\ |W|\le C/R$。只要在相关窗口上 $\psi_R(j)$ 取同一个线性函数，三个系数均为零。先把被积函数的绝对值在 $[b-R,b+R]$ 平均，再对 $b$ 积分。在 $I=[b-4R,b+4R]$ 上记 $D_b$ 为 $d+e$ 的平均。$f^2+u^2$ 的平均至多 $C(1+D_b)$。

**单一符号。** 设 $I$ 上 $\sigma u\ge0$。在内侧 $[b-3R,b+3R]$ 上，$|u|^3$ 的平均至多 $C(1+\sqrt{D_b})$。取支撑于 $I$、内侧为一的光滑非负截断，在 $u^3=f-2u''$ 中把导数移到截断即得。因此内侧 $u^2$ 的平均至多 $C(1+D_b)^{1/3}$。如果有相关窗口 $|j|\ge R^2$，就有 $D_b\ge cR^6$，用原系数界，费用至多 $CR(1+D_b)^{2/3}\le CD_b/R$。否则在 $P$ 中减去 $\sigma j$，余项使 $|P|\le C/R$。系数不全为零时必有一条长至少 $R$ 的弧，其 $\int |u|\le3\pi$，故 $D_b\ge c$，仍只需 $C D_b/R$。估计 $B-B_R$ 时对单一符号窗口有同样的两种损失，低端至多 $C/R$，高端至多 $C(1+D_b)^{1/6}$，两者均由 $C D_b/R$ 支付。此处直接以左端为 $b$ 即可。

**两种符号。** 这样的 $b$ 集合长度至多 $8R Z$。用于 $B-B_R$ 的弧均落在变号点的 $6R$ 邻域内，由 $|u|\le1+\sqrt d$ 和 Cauchy 不等式，积分损失至多 $C(R Z+\sqrt{R Z A})$。

为估计导数，只需取系数有贡献的混合中心，称其集合为 $E$。此时
$$
                  \sup_I S\le C R(1+\sqrt{D_b}).
$$
否则 $|S_x|\le|f|$ 使最小应力也大于一个充分大常数乘 $\int_I |f|$。写 $\theta_x=u$，有
$$
        (e^{i\theta}(u^2+2i u_x))_x=i e^{i\theta} f .
$$
向量的连续辐角在 $I$ 上变化不到 $\pi$，它与切角的差可一直取在 $[-\pi/2,\pi/2]$。于是所有 $|j|<2\pi$，系数必为零。

记 $\langle\cdot\rangle_b$ 为长 $2R$ 内窗口的平均。分三段得
$$
              \int_E\langle u^2\rangle_b\,db
                     \le C(R^3 Z+R^{-4}D).                          \tag{6}
$$
在 $S\le R^2$ 处用 $|E|\le8R Z$。在 $R^2\le S\le R^6$ 处，交换积分后用 (4) 的第二行及 $D$ 版本。在 $S>R^6$ 处，由 $\sup_I S$ 的上界有 $S\le C R^{-4}D_b$。于是
$$
  \int_E R\langle |uf|\rangle_b\,db
  \le C R^3\int_E\langle u^2\rangle_b\,db
          + C R^{-1}\int_E\langle f^2\rangle_b\,db
  \le C(R^6 Z+D/R).
$$
其余项由 $|E|$ 和 $D$ 直接估计。这就证明了 (5)。长度为 $R$ 的窗口若绕曲线许多圈，以上平均仍有同样的 Fubini 等式。

## 4　在相邻时间段之间更换窗口

在每一段选一个 $s_i\in[i,i+1]$，使 $Z(s_i)\le 4z_i,\ D(s_i)\le C a_i$。若末段不足一，先只在此前完整段选点。取 $R=R_0\max(1,a_j^{1/21})$，整个 $[s_{j-1},j+1]$ 都使用此值。最初一段从零出发。由 (3)、(5)，这段时间内 $B_R$ 的总变差和 $B-B_R$ 的积分，以及完整末段时在 $s_j$ 的差，都至多为
$$
 C\left(\frac{a_j}{R}+ R^6 a_j^{2/3}
        +R a_j^{2/3}+\sqrt R\,a_j^{5/6}\right)
                 \le C(a_j^{2/3}+a_j^{20/21}).
$$
起点只需 $B_R\le B$。这样依次估计 $B(s_j)$ 和 $\int_j^{j+1} B$，不会把前面已累计的转角乘上新的常数。用几何权重的求和与 Jensen 不等式，
$$
   \sum_{i\le j}(a_i^{2/3}+a_i^{20/21})\le C M_j .
$$
这证明 (1) 第一式。[下一篇](Exponential.zh.md)用到的正是时间积分，因而即使某些切片上 $B$ 很大也不影响结论。

若 $\sum_{i\le j} z_i^{10/7}\le C(1+j)$，并且 $z_j^{43/30}\log^{2/15}(2+z_j)\le C(1+j)$，则把 $z_j$ 换成 $b_j$ 后第二个界仍成立。可直接用 $b_j\le1+C\max_{i\le j} z_i$。其余充分条件用 $43/30<13/9<3/2$ 和 Jensen 不等式即可。
