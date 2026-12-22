# 从收敛展开得到单周期古解

[`ancient_branch`](../../Migration/Carrier/Departure/AncientCell.lean) 把[六个收敛级数](../UnstableExpansion/README.zh.md)还原成一条曲线。给定足够小的 $\delta>0$，同一个解可在任意 $0<r<1$ 处截断。写

$$
q(t)=r e^{\lambda t},\qquad U(t,x)=\mathrm{wave}(x)+v(q(t),x)N(x).
$$

对所有 $t\le0$，曲线有四阶连续空间导数和逐点时间导数，满足原始自由弹性流的法向方程，且
$U(t,x+2\pi)=U(t,x)+\mathrm{step}$。切向量在驻波标架中与 $1$ 的距离至多 $1/18$，所以处处非零。

## 如何核对方程和余项

- [`higher_deriv` 和 `higher_clock`](../../Migration/Carrier/Departure/ClassicalProfile.lean) 分别对空间和时间逐项求导。`profile_entries` 证明四个空间导数和时间导数属于同一个法向位移 $v$。
- `Exact.solution` 将实际曲线的标架代入多项式。正则性界允许反推原始方程。法向图参数可以带切向速度。
- `profile_error` 表明，在位移、前四个空间导数和时间导数的每个分量上，减去 $\delta q(t)\phi(x)$ 的相应分量后，误差至多 $C(\delta q(t))^2$。常数与 $r,t,\delta$ 无关。

这一结论只涉及有固定水平平移量的单周期曲线。末端的角度宽度和弯曲能量还要分别与驻波比较。

## 接续证明

[非线性古解越过严格拉直阈值](../SubcriticalExit/README.zh.md)给出角度宽度的一阶系数和弯曲能量的二阶系数，证明实际截面满足两个严格不等式。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Departure.AncientCellAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 708 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Departure/AncientCellAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Departure` 中 409 个声明，其中 319 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
