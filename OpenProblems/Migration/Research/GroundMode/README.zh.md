# 直接构造唯一的负特征方向

[`Jet.ground_state`](../../Migration/Carrier/GroundState.lean) 证明存在 $\mu<0$ 和实值光滑的 $2\pi$ 周期函数 $\phi$，使得

$$
 J\phi=\mu\phi,\qquad \int_0^{2\pi}\phi^2=1,\qquad
 \phi'(\pi)-\phi'(0)<0.
$$

$\phi$ 与两个平移方向正交。任意负特征值都等于 $\mu$，对应的实特征函数都与 $\phi$ 成比例。上面的范数与符号条件把比例也确定下来。这里 $J$ 是[平稳波](../StationaryWave/README.zh.md)的雅可比算子。

## 极值问题

所有积分均取一个周期。记 $Q(v)=\int vJv$，$j(v)=v'(\pi)-v'(0)$。在与平移正交的周期 $C^4$ 函数上取

$$
 m=\sup\{-Q(v):\|Jv\|_2=1,\ j(v)<0\}.
$$

曲率给出[严格的负试验方向](../CellIndex/README.zh.md)，且[正交于平移](../../Migration/Carrier/CenteredFields.lean)。[周期逆的一致估计](../../Migration/Carrier/InverseRayleigh.lean)给出有限上界。因此 $0<m<\infty$。归一化和换号表明

$$
 H(v)=Q(v)+m\|Jv\|_2^2\ge 0 .
$$

见[最优常数](../../Migration/Carrier/BestConstant.lean)和[分部积分恒等式](../../Migration/Carrier/GreenIdentity.lean)。

## 负指数为一为什么能给出收敛性

若上面两个归一化试验函数 $v,w$ 都满足 $Q\le -a$，其中 $a>0$，则 $j(w)v-j(v)w$ 的角度差为零，二次型非负。展开后用 $j(v)j(w)>0$ 得

$$
 \int vJw\le -a .
$$

再把 $H(v+w)\ge 0$ 展开，就得到[定量估计](../../Migration/Carrier/NegativeCone.lean)

$$
 m\|Jv-Jw\|_2^2\le 4(m-a).
$$

结合周期逆的估计，任何极大化序列都在整条实轴上[一致收敛](../../Migration/Carrier/MaximizingLimit.lean)。极限 $f$ 连续、周期且与平移正交。由 $Q(v)^2\le\int v^2$ 及 $m>0$，[极限非零](../../Migration/Carrier/NonzeroLimit.lean)。

## 极限满足四阶方程

对 $R=v+mJv$，用[显式周期逆](../PeriodicInverse/README.zh.md)解 $Ju=R$。将非负二次型 $H$ 的柯西不等式用于 $v,u$，得到

$$
 \|R\|_2^4\le H(v)H(u)\le C H(v)\|R\|_2^2 .
$$

所以极大化序列满足[方程误差趋于零](../../Migration/Carrier/ResidualBound.lean)。再取正交解 $JW=f$。由于 $J(W+mv)=(f-v)+R$ 在平方积分意义下趋于零，一致估计给出 $W+mf=0$。于是 [`Jet.ground_exists`](../../Migration/Carrier/ExtremalEquation.lean) 得到经典特征方程 $JW=-W/m$，再由四阶正则性增益得到[光滑性](../../Migration/Carrier/NegativeEigenfield.lean)。

若有两个互异负特征值，其特征函数正交，二次型在它们张成的平面上负定，违背负指数为一。[相同负特征值的两个解](../../Migration/Carrier/SimpleNegative.lean)则可消去 $j$，所得组合只能恒为零。

## 接续证明

[真实曲线的角宽变化](../AngleSide/README.zh.md)证明一阶角宽变化恰为两处切线角变化之差。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.GroundModeAudit`。本组 15 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 53 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/GroundModeAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier` 中 590 个声明，其中 465 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
