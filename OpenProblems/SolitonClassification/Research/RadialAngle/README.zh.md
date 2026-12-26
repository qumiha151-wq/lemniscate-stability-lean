# 中心角度与两端积分

[分类索引](../NearMinimum/README.zh.md) · [截面差分刚性](../TerminalRigidity/README.zh.md) · [角度能量恒等式](../BoundaryPair/README.zh.md)

## 中心端

[CenterMode](../../SolitonClassification/NearMinimum/CenterMode.lean) 把中心差分换回原弧长。若 $X,Y,W$ 是前三个极限分量，令 $\rho=(1+s)^{1/3}$，$t=3(\rho^4-1)/4$。则
$$
  k=\rho X(t),\quad v=\rho^2 Y(t),\quad F=\rho^3 W(t),\qquad
  k'=v,\quad v'=F,\quad F'=sk .
$$
三者均趋于零，转角 $\theta(s)=\int_0^{t(s)}X(r)\,dr$ 有有限极限。

[CoupledModes](../../SolitonClassification/NearMinimum/CoupledModes.lean) 中的 `Coupled.rigid` 验证两侧极限的反向关系。若两侧的极限转角相同，则这个共同值为零，且两侧的 $k,v,F$ 都恒为零。证明使用角度能量的单调性和两侧边界项相消，省去了额外的傅里叶积分计算。这里仍需由波段的匹配条件推出转角相同。

## 两端积分

[TwoEndIntegral](../../SolitonClassification/NearMinimum/TwoEndIntegral.lean) 给出移动长区间上的积分引理。若导数满足两端可积包络界，就可以把首尾两个固定窗口中的积分分别取极限，再让窗口增大。中段误差界为 $4000C\sqrt{1000/(1000+t)}$，其中 $t$ 是窗口宽度。

[RadialAngle](../../SolitonClassification/NearMinimum/RadialAngle.lean) 证明两条候选弧走到同一符号和高度的截面时，未除以归一化距离的实际转角具有相同极限。这个值由冻结轨道在截面之前的转角决定。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.RadialAngleAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1621 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/RadialAngleAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 1413 个声明，其中 995 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
