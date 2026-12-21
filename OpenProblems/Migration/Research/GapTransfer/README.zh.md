# 从曲线逼近到共同分隔线

第 13 节的最后一步要比较两条**整曲线**。给定单位向量 $v$，令 $h(z)=\operatorname{Re}(\overline v z)$，并记

$$
 g_v(X,Y)=\min h(Y)-\max h(X).
$$

[极值刻画](../../Migration/Carrier/DirectionalGap.lean)表明，$g_v>a$ 等价于任取初始点和终止点，它们的投影差都大于 $a$。两个参数独立。

## 初始侧和终止侧需要不同的估计

设 $U$ 为正则、单圈无自交的 $C^1$ 闭曲线，$b>0$ 为平稳波的平均水平速度。假定一列 $C^1$ 曲线 $D_n$ 的周期为 $2n\pi$，且对所有 $x$ 一致满足

$$
 |D_n(x)-nb\,U(x/n)|\le C,\qquad
 |D'_n(x)-U'(x/n)T_0(x)|\le\eta_n,\qquad \eta_n\to 0 .
$$

[`Gap.Start`](../../Migration/Carrier/PreparedStart.lean)给出三个结论。对所有充分大的 $n$，宏观初始曲线 $X_n(s)=D_n(ns)/(nb)$ 正则且无自交，长度趋于 $L(U)/b$，每一点到 $U$ 的距离至多为 $C/(nb)$。[弦长下界](../../Migration/Carrier/SeparatingLine.lean)从正则性和单圈单射性推出。

终止侧只需[单向的距离控制](../../Migration/Carrier/ImageError.lean)。若 $X$ 的每一点距参考曲线 $U$ 某点至多 $e_0$，而 $Y$ 的每一点距 $V$ 某点至多 $e_1$，则

$$
 g_v(X,Y)\ge g_v(U,V)-e_0-e_1.
$$

允许终止曲线自交，也不需要把两个时刻的参数逐点配对。

## 一个方向与一条直线

若 $g_v(U,V)>B L(U)/b$，则 [`Gap.Start.margin`](../../Migration/Carrier/LimitMargin.lean) 给出 $r$ 和 $\delta>0$，使所有充分大的 $n$ 与所有距 $V$ 满足上述单向误差 $\delta$ 的连续曲线 $Y$ 同时满足

$$
 \max h(X_n)<r,\qquad
 \min h(Y)>r+B L(X_n)+\delta .
$$

因此 $h=r$ 是一条共同分隔线。用稿中的具体常数，若 $B,H>0$，$\max h(U)\le H/8$，$\min h(V)\ge H$ 且 $L(U)<bH/[16(1+B)]$，则终止侧允许误差 $H/8$。[`Gap.height_separation`](../../Migration/Carrier/HeightSeparation.lean)可取 $r=H/4$，并给出 $g_v(X_n,Y)>B L(X_n)+H/2$。

这些定理完成从两端估计到间隔的推导。要用于解析稿的主定理，还需为同一条弹性流建立这两端的估计。

## 接续证明

[光滑重启与精确极限](../SmoothRestart/README.zh.md)保持同一观测时刻、分隔线和能量增长系数。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.GapTransferAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 133 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/GapTransferAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier` 中 1409 个声明，其中 1080 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
