# 倒数时间下的斜率联合光滑

[`joint_vector`](../../Migration/Carrier/Flattening/ReciprocalFlow.lean) 证明，等速单胞的空间导数在 $s=1/t$ 下可以光滑地穿过 $s=0$。在 $s\le0$ 延拓值恒为 $P/(2\pi)$，其中 $P>0$ 是单胞的端点位移。

## 从相对角度恢复方向

[`balance`](../../Migration/Carrier/Flattening/FixedDisplacement.lean) 把守恒的端点位移写成
$$
 X_x(t,0)\,J=P,\qquad J=\int_0^{2\pi} e^{i\varphi(t,x)}\,dx .
$$
因此 $J$ 永远非零，可以同时恢复
$$
 X_x(t,x)=P e^{i\varphi(t,x)}/J,\qquad |X_x|^{-4}=(|J|/P)^4.
$$
只需研究相对角度 $\varphi(t,x)=\theta(t,x)-\theta(t,0)$。

## 时间求导不再产生奇点

记 $u_k(s,x)=s^{-k}\varphi(1/s,x)$，在 $s\le0$ 延拓为零。上一组已证明所有 $u_k$ 的各阶空间导数联合连续。

倒数时间求导产生两个新权重。第一项是 $-k u_{k+1}$。在方程右端的每一项中选取一个角度导数，把来自换时的权重全部放在这个因子上，它就变成 $u_{k+2}$ 的相应导数。其余系数只依赖 $u_0$。最后减去在 $x=0$ 处的值，保持相对角度的定义。

`change_all` 用积分证明新方程在零点依然成立。由该方程对所有权重同时归纳，每一步多得到一阶时间正则性。再用上面的位移公式，就得到原坐标系下的斜率延拓。

## 接续证明

[单胞松弛条件自动成立](../AutomaticExit/README.zh.md)对任意光滑正则周期曲线给出一致的快导数估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Flattening.ReciprocalFlowAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1255 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Flattening/ReciprocalFlowAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Flattening` 中 146 个声明，其中 125 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
