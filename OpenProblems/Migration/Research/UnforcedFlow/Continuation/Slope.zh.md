# 从变分到曲率比较

[主定理](../../../Migration/SlopeFinal.lean) · [常速曲线族](../../../Migration/SlopeFamily.lean) · [各段求和](../../../Migration/SlopeChain.lean) · [严格改进](../../../Migration/SlopeStrict.lean) · [内核审计](SlopeVerification.json)

固定观察时刻，取一条参考路径。令每个起点沿精确方程演化到观察时刻，比较所得曲线的曲率。改变起点时，曲率的导数含有法向变分的二阶导数。这一项在起点接近观察时刻时有奇性，但可以用同一个有界函数的导数控制。不必逐段支付固定的平滑误差。

**结论的范围。** 主定理 `Funding.reference_strict` 证明了从参考数据条件到严格分离的蕴涵。它不再假设未知解的曲率能严格改善。它尚未给出满足条件的具体参考数据。尤其是不可把已有的粗残差表直接当作下述加权总和的证明。

## 比较时选择一个共同的原点

设 $C(v,x)$ 是一族光滑浸入，每条曲线按常速 $R(v)$ 参数化，$x$ 的周期为 $p=2\pi$。设 $Z,W$ 是沿 $v$ 方向变分的法向和切向分量，$\ell$ 是弧长。固定观察尺度 $r>0$，写 $F=R\kappa/r$。保持速度在空间上恒定给出了

$$
 R'/R=-\langle\kappa Z\rangle,\qquad W_\ell=\kappa Z-\langle\kappa Z\rangle .
$$

其中 $\langle\cdot\rangle$ 是圆周平均。取 $\theta'=-W(v,0)/R(v)$ 后，$F(v,x+\theta(v))$ 的导数只含切向差 $W(v,x+\theta)-W(v,0)$。于是同一个平移对全体 $x$ 有效。设

$$
 |F|\le2,\qquad |(R/r)^2\kappa_\ell|\le2,\qquad
 \langle Z^2\rangle\le M^2,\quad |Z|\le 2M/h,\quad |R^2 Z_{\ell\ell}|\le2M/h^5.
$$

由 [shifted_estimate](../../../Migration/ClockworkEstimate.lean) 及 [family_change](../../../Migration/SlopeFamily.lean) 得到导数上界

$$
 (2+pr)\frac{2rM}{R}+
 \frac{2M/h^5+4r^2(2M/h)}{Rr}.
$$

若这个上界不超过 $B'(v)$，则两端的曲率经一次平移后相差至多 $B(b)-B(a)$。证明先在开区间内部构造 $\theta$。逼近两个端点时，利用相位圆周的紧致性和曲率连续性即可，见 [shifted_ends](../../../Migration/SlopeEnds.lean)。即便切向速度的原函数在端点没有极限，比较仍然成立。

## 一个跨越所有区间的有界原函数

第 $i$ 段为观察段，$T$ 是观察时刻距共同终点的物理时间，$r=k_i$。第 $j$ 段为启动段，$v$ 是沿参考路径反向增长的角时间，$t_j'=\rho_j^4$。记

$$
 t=t_j(v)-T>0,\qquad
 h=\min\{t/16^4,(9r)^{-4}\}^{1/8},\qquad
 D=\sqrt{\mathrm{loadMass}_j(v)/p}\exp\bigg(\sum_{m=i}^j b_m\bigg),
 \quad b_m=1.005 S_m k_m^4 .
$$

$S_m$ 是第 $m$ 段宽度。由[中点重启](Half.zh.md)，变分满足上述估计，$M=2D/5$，$R\ge7$。因为 $rh^2\le1/9$，上式化为 $r^2D+3D/(25rh^5)$。若 $h^2=1/(9r)$，从 $r\ge4$ 得第二项至多 $15r^2D$。

若 $t/16^4\le(9r)^{-4}$，令

$$
 y=r^2(t/16^4)^{3/8},\qquad \psi_r(t)=\frac{y}{1+y}.
$$

此时 $y^2\le r/729\le300/729$，且 $t_j'\ge3000$。因此

$$
 \frac{d}{dv}\psi_r(t_j(v)-T)
 =\frac{3r^2 t_j'(v)}{8\cdot16^4 h^5(1+y)^2}
 \ge\frac{r^2}{256h^5}.
$$

在这个窗口内，$D\le r^4/10^{12}$。为证明它，先用[原表的整数比较](../../../Migration/SlopeTable.lean)得到每段 $b_m\le1/4$ 和载荷上界。至多两个不完整的端段各取 $1/4$。对完整的中间段，$k_m\le5r/4$ 及 $t_m'\ge3000$ 给出 $b_m\le r^4\Delta t_m/1000$，故指数因子不超过 $2$。再用时间多项式的峰值定理即可，见 [mesh_source](../../../Migration/SlopeSource.lean)。

合并长短两种情况可得

$$
 \big|\partial_v F(v,x+\theta(v))\big|
 \le16r^2 D+10^{-6}\frac{d}{dv}\psi_r(t_j(v)-T).
$$

## 总和与严格改进

对每个启动段应用柯西不等式，定义

$$
 A_{ij}=\sqrt{\frac{S_j}{p}\int_0^{S_j}\mathrm{loadMass}_j(v)\,dv}
 \exp\bigg(\sum_{m=i}^j b_m\bigg).
$$

任取该段的子区间，$D$ 在其上的积分至多 $A_{ij}$。相邻段交界处启动的精确轨道相同，各段的相位可相加，$\psi_r$ 的差逐项相消，只余一个不超过 $1$ 的差。若参考数据通过

$$
 \forall i,\qquad k_i^2\sum_{j=i}^{453} A_{ij}\le10^{-6},
$$

则总误差至多 $17\cdot10^{-6}$。再计入初始闭合投影允许的 $2\cdot10^{-6}$，得到 $19\cdot10^{-6}<1/50000$。这个论证只用已经通过检验的更早起点，能用于首次接触时刻。[二阶导数估计](Mild.zh.md) 同时把闭界 $6$ 改进到 $5.9$。这就完成了严格改进所需的两个步骤。

## 仍须证明的输入

`Archive.Funding.reference_strict` 要求同一存档的 `Checks`、`Covered`、`Funding`、时间尾项数上界，以及 `ReferenceTests`。后者包括参考曲率的连续性、辅助矩阵的二次型估计、短时窗口内参考角的导数与漂移界、初始投影误差、上面的加权总和。已有网格的 454 行整数比较只涉及尺度、每段增长和表列载荷大小。证明这些表值确实控制某个具体光滑参考路径是另一个步骤。
