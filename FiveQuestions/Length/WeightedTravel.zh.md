# 只用带应力权的耗散和一次曲率量恢复全长

[全长估计的最佳权重](Average.zh.md) · [平行直线上的往返次数](Crossings.zh.md) · [局部能量恒等式](Travel.zh.md) · [从一个应力积分得到这两个量](Charge.zh.md)

以下对任何光滑闭合平面自由弹性流成立。$X_t=-FN$，$k$ 为有向曲率，$p=k_s$，$e=k^2/2$，$F=k_{ss}+k^3/2$，$W=eT+pN$，$R=|W|$，$s$ 是弧长。允许切向换参。这里的 $R$ 是应力大小。

取 $\lambda>0$，定义
$$
 B_\lambda(t)=\int\frac{e}{\sqrt{\lambda^2+e}}\,ds,\qquad
 G_\lambda(t)=\int\frac{\lambda^{1/2} F^2}{(\lambda^4+R^2)^{3/8}}\,ds .
$$
$B_\lambda$ 的被积式在大曲率区只与 $|k|$ 同阶。在大应力区，$G_\lambda$ 的权重随 $R$ 按 $R^{-3/4}$ 下降。

**定理。** 在任意 $0\le S\le\lambda^{-4}$ 上有绝对常数估计
$$
 \boxed{\displaystyle
 \lambda L(S)\le C\left(\lambda L(0)+ B_\lambda(S)+
          \int_0^S \big(\lambda^4 B_\lambda(t)+G_\lambda(t)\big)\,dt\right).}       \tag{1}
$$
这里保留全部遍历，右端不含初始弯曲能。可以将任一时刻作为零时刻。

困难在于，若一小段高速运动的应力极高，$G_\lambda$ 可能远小于普通的速度平方积分。下面证明，若这段运动能使曲线穿过一个新的固定宽度，那么它必须同时在局部留下足够的 $B_\lambda$ 或 $G_\lambda$。证明的关键乘积为 $E^2 B G$，使能量递推的最高幂次降到 $29/30$。

## 1　单位宽度的单次穿越

将位置乘以 $\lambda$，时间乘以 $\lambda^4$，可取 $\lambda=1$。写
$$
 b=\frac{e}{\sqrt{1+e}},\qquad g=\frac{F^2}{(1+R^2)^{3/8}} .
$$
任取单位向量 $v$ 及高度 $a$。令 $d=X\cdot v-a$。在参数圆与 $[0,S]$ 的乘积上取 $\{d>0\}$ 的一个连通分支 $\Omega$，要求不碰初时底面。若其中有一点 $d\ge1$，则
$$
             \iint_{\Omega\cap\{d\le1\}}(b+g)\,ds\,dt\ \ge c>0 .       \tag{2}
$$
负方向同理。证明时把整个分支截到首次到达高度一的时刻，不要求截后仍连通。首次到达存在，因分支在正高度处相对闭，时空柱紧。以下均指截后的集合，记 $B_*,G_*$ 为其中 $b,g$ 的时空积分。可以假定 $B_*+G_*\le1$。

在一个时刻，以下标 $r$ 表示限制到 $\Omega_r=\Omega\cap\{d>r\}$ 的切片，写
$$
 E_r=\int_{\Omega_r} e,\quad D_r=\int_{\Omega_r}F^2,\quad
 B_r=\int_{\Omega_r} b,\quad G_r=\int_{\Omega_r}g,\quad
 A(r)=\sup_t E_r(t)+\int D_r(t)\,dt .
$$
$A(0)$ 有限，未假定其有统一上界。所有空间积分用当前弧长。

### 一段空间上能有多大的应力

对 $0<w\le1$，记 $H=\sup_{\Omega_{r+w}}R$，空集取零。下式中的常数独立于 $w$，
$$
 (1+H)^{7/4}\le C\left(
     w^{-7/2}+G_r+(E_r G_r)^{7/9}
             + w^{-14/15}(E_r^2 B_r G_r)^{7/15}\right).               \tag{3}
$$

在任一点 $R=H_1\ge C_0/w^2$ 处出发。因 $W_s=FN$，
$$
        |\partial_s(1+R)^{5/8}|\le C\sqrt g .
$$
沿参数圆选一个方向使起点的有向应力在 $v$ 上投影非负。取小的绝对常数 $\delta$，拟走的长度为
$$
 l=\min\{L,\ \delta^2 H_1^{5/4}/G_r,\
                     \delta^2(w^2 H_1^{5/4}/G_r)^{1/3}\}.
$$
零分母取无穷大。在离开 $\Omega_r$ 以前，应力大小与 $H_1$ 可比，且
$|W-W(0)|\le C H_1^{3/8}\sqrt{lG_r}\le C\delta H_1$。在
$T=e W/R^2-p JW/R^2$ 中，$J$ 表直角旋转。把第一项的 $W/R^2$ 固定在起点，对第二项分部积分，所得位移与
$\pm W(0)H_1^{-2}\int e$ 的误差至多
$$
 C\left(l^{3/2}\sqrt{G_r}/H_1^{5/8}+1/\sqrt{H_1}\right).
$$
确实，第二项的端点大小由 $|k|/R$ 控制，内部由
$C H_1^{-3/2}\int|F|$ 控制。上述误差小于 $w/2$，所以这一步不会离开。若 $l=L$，闭合给 $E_r\le C\delta H_1L$。另一方面总绝对转角至少为 $2\pi$，故 $L\sqrt{H_1}>1$，沿整段有 $E_r\ge c H_1 L$，矛盾。后一估计用[局部能量稿第 2 节](Travel.zh.md)的单位区间论证，在 $z=\sqrt{H_1}s,\ U=k/\sqrt{H_1}$ 下，$U^4/4+U_z^2$ 有统一正上下界。每个长度介于 $1/2$ 与 $1$ 的小段上 $\int U^2 dz$ 有正下界，否则 $U$ 很小时导数必定号且离零有正距离。

若 $l\sqrt{H_1}\le1$，两个可能的步长分别给 $H_1^{7/4}\le C G_r$ 或 $w^2 H_1^{11/4}\le C G_r$。后者因 $w^2H_1\ge1$ 也足够。否则同一单位区间论证给
$$
           E_r\ge c H_1 l,\qquad B_r\ge c \sqrt{H_1}\,l
$$
（因 $e\le C H_1$）。第一种步长有 $E_r G_r\ge cH_1^{9/4}$。第二种步长把两份能量和一份 $B_r$ 合用，得到
$$
           E_r^2 B_r G_r\ge c H_1^{5/2}l^3G_r
                                =c' w^2 H_1^{15/4}.
$$
这证明 (3)。取时间积分，$S\le1$，$B_*,G_*\le1$，由 $7/15+7/15<1$ 得
$$
        \int(1+H)^{7/4}dt\le Cw^{-7/2}(1+A(r)^{14/15}).              \tag{4}
$$

### 局部能量递推

以下用 $A=A(r)$，在固定宽度的不同部分用 (4)，相应 $w$ 可换成 $w/4$。以 $\Omega_{r+w/4}$ 上的应力上确界为 $H$。由
$(kp)_s=R^2-3e^2+kF$ 乘平滑截断的平方再积分，
$$
 \int_{\Omega_{r+w/2}}R^2
     \le C\left((H+w^{-2})E_r+\sqrt{E_rD_r}\right).                  \tag{5}
$$
截断在 $\Omega_{r+w/4}$ 内，导数至多 $C/w$，含 $p$ 的交叉项用左侧带截断积分的一半及 $CE_r/w^2$ 控制。于是
$$
 \iint_{\Omega_{r+w/2}}(1+R^2)^{3/8}
                 \left(R^2/w^2+e/w^4\right)
          \le C w^{-6}\big(A+A^{29/15}\big).                         \tag{6}
$$
具体地，(5) 第一项至多需要 $w^{-2} A\int(1+H)^{7/4}$ 和
$w^{-4}A\int(1+H)^{3/4}$，分别用 (4) 和它的 $3/7$ 次幂。第二项需要 $w^{-2}A(\int(1+H)^{3/2})^{1/2}$。这些均在所给界内，特别是 $1+14/15=29/15<2$。

取在 $\Omega_{r+w}$ 上等于一、支撑于 $\Omega_{r+w/2}$ 内的空间截断 $\chi$，用 $d$ 的光滑函数，分支外取零。由[局部能量式 (5)](Travel.zh.md)
$$
 \frac d{dt}\int\chi e+\int\chi F^2
     =-\int F\big((3eN+2pT)\cdot\nabla\chi
                                 +k\,\nabla^2\chi(T,T)\big).
$$
初始积分为零。把速度平方的权重选为 $g$ 中所用的权，另一因子正由 (6) 控制。积分到各个终点并取上确界，得到
$$
        A(r+w)\le C w^{-3}\sqrt{G_*}
                              (A^{1/2}+A^{29/30}).
$$
因此对任意 $0<\theta<1$ 有
$$
              A(r+w)\le\theta A(r)+C_\theta w^{-90}G_* .             \tag{7}
$$
这里 $G_*^{15}\le G_*$。取 $\theta=2^{-91}$，令 $r=w=2^{-j-1}$，$j=1,2,\ldots$。从 $A(1/2)$ 开始代入，所得几何级数收敛，$A(0)$ 前的系数趋零，故 $A(1/2)\le C G_*$。

最后取在 $\Omega_{3/4}$ 为一、支撑在 $\Omega_{1/2}$ 内、$|\nabla\chi|\le C\sqrt\chi$ 的截断。由
$(\int\chi\,ds)'=\int(\chi k-\nabla\chi\cdot N)F\,ds$，
$Y=\sup_t\int\chi\,ds$ 满足
$Y\le C(G_*+\sqrt{G_* Y})$，所以 $Y\le C G_*$。到达高度一时，若不能在该切片的 $\Omega_{3/4}$ 内走出长度 $1/4$，则整条曲线都在其中，此时 $2\pi^2\le LE\le C G_*^2$。否则 $1/4\le C G_*$。两种情况都给 (2)。

## 2　恢复整条曲线的长度

按[平行直线稿](Crossings.zh.md)取每个方向的上、下两个半平面。终点的宽度一交替对数比初点的零宽度交替对数多出的部分，不超过到达宽度一的全新连通分支数。由 (2)，固定方向的这个非负差在高度 $a$ 上的积分至多
$$
 C \int_{\mathbb R}\int_0^S\int_{\{|X\cdot v-a|\le1\}}
               (b+g)\,ds\,dt\,da
              =2C\int_0^S\int(b+g)\,ds\,dt .
$$
原因是固定 $a$ 时不同分支不交，且每个分支只截到它自己第一次到达宽度一。这样才无须以整幅图的直径作乘数。

再由同稿 (6) 对方向积分，
$$
       L(S)\le L(0)+\int_{t=S}|k|\,ds
                            +C\int_0^S\int(b+g)\,ds\,dt .
$$
用逐点的 $|k|\le1/2+C b$ 吸收 $L(S)/2$，得到 (1)。缩放回去，$\int b$ 等于 $B_\lambda$，$g$ 的时空积分恰是 $G_\lambda$ 的时间积分。

[下一篇](Charge.zh.md)把两个输入都写进同一个准确的演化公式。
