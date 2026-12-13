# 用二阶矩阵检验法向误差的增长率

[前一节](Response.zh.md) 把高度控制归结到法向残差沿真实轨道的传播。这里给出一个只涉及曲线本身和三个辅助函数的充分条件。对同一时刻的曲线，满足条件的同一组三个函数适用于所有光滑周期扰动。它们无需随时间连续变化。

## 配方

在任意正时间切片上，取长度尺度 $\sigma>0$，记 $D=\sigma\partial_\ell$，$v=\sigma\kappa$，$w=\sigma^2\partial_\ell\kappa$。对任一光滑周期函数 $Z$，写 $x=Z$，$y=DZ$，$z=D^2Z$。能量二次型的密度乘以 $\sigma^4$ 后为

$$
q=-z^2+\frac52 v^2y^2+7vwxy+
\left(\frac12 w^2-\frac54 v^4\right)x^2 .
$$

取周期辅助函数 $a,b,c$，令 $H=cx^2+2bxy+ay^2$。下面的矩阵只需要曲率和一阶弧长导数。

$$
G=\begin{pmatrix}
1-\frac12 w^2+\frac54 v^4+Dc-b^2 & Db+c-ab-\frac72 vw\\
Db+c-ab-\frac72 vw & Da+2b-a^2-\frac52 v^2
\end{pmatrix}.
$$

展开便得

$$
x^2+DH-q=(z+bx+ay)^2+
\begin{pmatrix}x&y\end{pmatrix}G\binom{x}{y}.
$$

只要两个对角元非负且行列式非负，右端就非负。积分时 $\int DH\,d\ell=0$。于是 $\sigma^4\mathcal Q_X(Z)\le\int Z^2\,d\ell$。这里的 $D$ 只在本节表示微分算子。

[配方与半正定性](../../../Migration/SquareIdentity.lean) · [周期积分](../../../Migration/SquareField.lean) · [任意光滑试探函数](../../../Migration/SquareBound.lean)

代码在原始标签里计算。若标签为 $\xi$，速度为 $p=|\partial_\xi X|$，则 $\partial_\xi H=(p/\sigma)DH$。这说明即使空间速度随标签变化，同一个证明也成立。矩阵判据能直接使用，还有一种兼容旧表的使用方式。

## 与旧参考曲线证书的关系

旧式判据中的参考曲率及导数记为 $v_*,w_*,j_*$，满足 $Dv_*=w_*$，$Dw_*=j_*$。把旧的第三个辅助函数 $c_*$ 改为

$$
c=c_*+\frac72 v_*w_*,\qquad
Dc=Dc_*+\frac72(w_*^2+v_*j_*).
$$

在参考轨道上代入 $G$，得到旧矩阵的三个条目。若参考矩阵每个对角元都至少比非对角元的绝对值大 $m$，写 $\delta=\frac72|vw-v_*w_*|$。下面两个标量检验保证真实切片的矩阵半正定。

$$
\frac52(v^2-v_*^2)+\delta\le m,\qquad
\frac{w^2-w_*^2}{2}-\frac54(v^4-v_*^4)+\delta\le m.
$$

[扰动不等式](../../../Migration/SquareTube.lean) 和 [辅助函数的变换](../../../Migration/SquareReference.lean) 已在 Lean 中证明。这个用法仍需要参考曲线的二阶曲率导数。真实曲线只进入 $v,w$。

## 从矩阵到整个时间区间

对观察时钟修正后的场 $W$，令 $M=\int W^2\,d\ell$。由 $M'=2\mathcal Q_X(W)$ 得 $M'\le 2M/\sigma^4$。[增长率定理](../../../Migration/SquareRate.lean) 将此结论用于真实解。时段可以不等长，分段点不要求两边的矩阵相同。每段取连续函数 $P$，段内可微，且 $P'\sigma^4\ge 2$。则该段将 $M$ 的上界乘以 $\exp(P_{\rm end}-P_{\rm start})$。

令 $R$ 为真实等速半径，$\rho$ 为参考半径，$k>0$ 为该段采用的谱尺度，$\sigma=R/k$。参考时钟满足 $d\tau/du=1/\rho^4$。若 $\rho^4\le1.005 R^4$，取 $P=2\cdot1.005\,k^4\tau$，即满足所需导数条件。若 $\Delta\tau\le h$，**平方积分**的传播因子至多为 $\exp(2\cdot1.005\,k^4 h)$，**范数**的因子至多为 $\exp(1.005\,k^4 h)$。

[逐段积分](../../../Migration/SquareWindows.lean) · [参考时钟换算](../../../Migration/SquareClock.lean) · [本组审计](SquareVerification.json)

## 仍需验证的输入

这里的推论以实际曲线上的半正定矩阵为条件。若采用旧表，还需把具体参考系数、速度、曲率及导数的包围界、真实与参考时钟的比值逐一接到对应的时间段上。现有表的复算没有自动构造这些 Lean 对象。源项和各段接头也须与同一组真实解匹配。上述结论没有把这些条件当作已完成的事实。
