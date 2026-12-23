# 整段过去时间的背景曲线与分离余量

[`Window.embedded`](../../Migration/Carrier/EvenHeat/PastEmbedding.lean) 把真实脉冲、[两项偶热解](../PulseBalance/README.zh.md)和[奇热解](../SheetGap/README.zh.md)组成文稿中的背景高度
$$
 h(t,q)=y_p(t,q)+b_1(t,q)+b_2(t,q)+u(t,q).
$$
在 $t\le0$ 的每个时刻，曲线 $(\cos q,h(t,q))$ 周期为 $2\pi$，在一个半开周期上单射，导数处处非零。对 $0<q<\pi$，有 $h(t,q)-h(t,-q)\ge2e\sin q$。两端的高度导数分别为 $d(t)$ 和 $-d(t)$，在切换时刻恰为 $\pm(e+D_*)$。

## 对非线性修正的要求

`Window.perturbed` 允许加上任意可微周期函数 $R$。若 $|R'|\le c$ 且 $\pi c<2e$，则上述单射性和正则性保持，分离下界变为 $(2e-\pi c)\sin q$。`Window.uniform` 取 $c=e/\pi$，给出 $e\sin q$ 的余量。修正本身可以含有常数项。

## 切换时保留的误差

`Window.at_switch` 对偶数频率代入[切换常数](../CubicShift/README.zh.md)和全部高度项，剩下的误差正好是 $Y_1(0,q)/n^2+R(q)$。`Window.odd_terminal` 给出奇热解的上界 $5e$、下界 $e\sin q$ 和端点导数。这里的背景和修正后曲线的几何结论不提供非线性修正的存在性。

## 接续证明

[从修正半径到式（4.2）的三个阈值](../CorrectionRadius/README.zh.md)统一处理固定次数的对数损失和二阶导数的额外代价。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.EvenHeat.PastEmbeddingAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 111 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/EvenHeat/PastEmbeddingAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.EvenHeat` 中 470 个声明，其中 367 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
