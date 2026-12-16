# 用同一套方程处理两个转弯

[英文短稿](MovingChart.tex) · [逐文件核验记录](verification.json) · [Lean 公理检查](../../Migration/FlowAudit.lean) · [上一部分的椭圆估计](../Phase/README.zh.md)

本文只讨论二阶辅助方程。原问题是四阶自由弹性流的整条闭曲线能否从上半平面移到下半平面。[已经核验的闭曲线实例](../../Native/README.zh.md)保留独立的有限计算。这里的新推导没有用到那组数据。要用本方法重新证明迁移，还需构造符合要求的闭曲线轨道，并证明它能由真正的弹性流实现。

## 闭曲线换参

令 $Y(t,a)$ 满足

$$Y_t=-|Y_a|^{-2}\partial_a(Y_a/|Y_a|^2).$$

考虑能写成 $Y(t(\tau),a(\tau,q))=A(\tau)(\cos q,y(\tau,q))$ 的曲线。换参时要跟踪点的运动。取 $A>0$，$t_\tau=A^4$，$\alpha=A_\tau/A$，$m=a_q>0$，$\beta=a_\tau/m$。以下撇号表示对 $q$ 求导。记

$$s=\sin q,\quad c=\cos q,\quad z=y',\quad M=s^2+z^2>0,\quad D=m/M,\quad B=D^2.$$

守恒律 $m_\tau=(m\beta)'$ 恢复材料坐标 $a$。再加上下列方程，就与原来的二阶方程等价。

$$B=\alpha+sj,\qquad\beta=B'/2+cj,\qquad y_\tau=-\alpha(y+y'')+j(cz-sz').$$

推导只用到向量 $(B-\alpha,\beta-B'/2)$ 与 $(s,c)$ 平行。二者做内积就得到唯一的 $j$。即使 $s=0$，整个过程也没有除以零。这时必须有 $B=\alpha$，$z\ne0$，$\beta=3B'/2$。若两端逐渐变薄，估计还要处理 $1/z$ 的增大。

在 $s\ne0$ 的内部，令 $U=s^2(B-\alpha)$。材料坐标满足 $a_\tau=D(1+z^2/s^2)U'/2$。其中 $D$ 来自 $m=DM$，是非线性公式的一部分。

- [等价性与唯一性](../../Migration/FlowRegular.lean)及[通量](../../Migration/FlowCoordinates.lean)
- [高度、斜率和密度在转弯处的演化](../../Migration/FlowEvolution.lean)及[等价的守恒律](../../Migration/FlowConservation.lean)
- [由密度恢复坐标](../../Migration/FlowCurrent.lean)及[恢复同一周期的解](../../Migration/FlowBidirectional.lean)

## 整条实线上的平移剖面

令 $Y(t,a)=te_1+X(a-vt)$，假设 $X$ 正则且至少有一点竖直分量的导数为正。令 $W=X'/|X'|^2$，此处撇号指材料坐标导数。由方程推出 $h=W_2$ 处处为正。两个极限 $h_\pm=h(\pm\infty)$ 都存在。除去材料坐标和位置的平移后，**每一对非负且不同时为零的端值，恰好对应一个剖面**。

用 $x=-W_1/h$ 作坐标，可写成

$$
v=\frac{h_+-h_-}{\pi},\qquad
H(x)=\frac{h_++h_-}{2}+v\arctan x,\qquad
\frac{da}{dx}=H^3(1+x^2),\qquad
\frac{dX}{dx}=H^2(-x,1).
$$

两端相等时形状是抛物线。若某一端为零，则该端的材料坐标仍会趋向无穷远。证明只需要 $\sin u\le u$，它给出 $H(x)\ge(h_-+h_+)/(\pi\sqrt{1+x^2})$，从而 $da/dx$ 至少是正数乘以 $1/\sqrt{1+x^2}$。

- [从原方程在一个时刻提取剖面](../../Migration/FlowTurnConverse.lean)及[方向的保持](../../Migration/FlowTurnOrientation.lean)
- [所有斜率都能取到](../../Migration/FlowTurnCover.lean)及[端值为零时的下界](../../Migration/FlowTurnBound.lean)
- [端值、存在与唯一性](../../Migration/FlowTurnEnds.lean)及[等价关系](../../Migration/FlowTurnShift.lean)

## 核验范围

28 个文件包含命名空间 `MigrationGeometry.Chart` 的 548 个声明。Lean 4.33.1 的检查只发现标准公理。加入这些文件后的 Migration 项目主入口和 35,413 个声明的公理检查都通过。可以在 Migration 项目内分别运行 `lake build Migration.FlowAudit` 和 `lake build Migration.AxiomAudit`。数字不包括单独的 Native 轨道证书。英文短稿中的椭圆代入、折叠变量的改写和两个端部形状示例用于说明公式，未作为独立 Lean 定理列入核验。
