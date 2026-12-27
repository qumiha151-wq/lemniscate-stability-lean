# 相位坐标中的输运抵消

[验收项 L2](../../../Completion.zh.md) · [原稿第四节](../LongChords/PhaseCoordinates.md) · [双时刻公式](../PhasePullback/README.zh.md) · [Lean 入口](../../LengthGrowth/LongChords/TransportLaw.lean)

`Balance.phase_transport` 证明原稿式 (10) 的周期测试函数形式。对任一固定的 $P$ 周期 $C^1$ 函数 $\phi$，两个位置分量分别满足

$$
\frac{d}{ds}\int_0^P\phi(a)\widetilde X(a,s)\,da
  =\int_0^1 \phi(A(y,s))(nR-X_yJ)(y,s)\,dy
$$

左边的积分在内部钟时区间是 Lipschitz 函数，等式在该区间几乎处处成立。这里 $s$ 表示钟时。测试函数固定后取满测集，使用可数族时可以取交集。

## 直接从两时刻公式求导

- [`slope_return`](../../LengthGrowth/LongChords/ReturningSlopes.lean) 对几乎每个 $s$ 找到趋于 $s$ 的异点序列，使 $X_y$ 在空间 $L^2$ 中强收敛。只须沿序列使平方范数不增。做不到这一点的时刻是严格局部极小点，每个都可以用一个有理端点区间单独标出。原函数的收敛再给出强收敛。
- [`Passage.error`](../../LengthGrowth/LongChords/TransportLaw.lean) 固定 $s$ 的系数，用原函数的二阶余项和 Cauchy–Schwarz 不等式控制误差。除以 $|t-s|$ 后，误差由常数倍的 $\|X_y(t)-X_y(s)\|_2+|t-s|$ 控制。
- `Passage.differentiate` 先用双时刻恒等式证明标量积分的 Lipschitz 界。它几乎处处可微，故可沿上面的序列计算导数。`cancel_transport` 把两个测试中的同一通量准确消去，留下 $nR-X_yJ$。这一步允许 $n=0$，也允许物理时间停走。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.TransportLawAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 341 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/TransportLawAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 4731 个声明，其中 3427 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
