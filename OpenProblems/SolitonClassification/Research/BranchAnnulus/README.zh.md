# 无理转角的轨道闭包

[基准稿末段](../../Pitch/CandidatePitchBranchScope.txt) · [分支构造](../PitchDensity/README.zh.md) · [闭合判据](../BranchCost/README.zh.md) · [已认证分支上的结论](../../PitchLinuxFollowup/Branch/ConcreteAnnulus.lean)

若本分支的块转角除以 $2\pi$ 是无理数，则无限延拓剖面的像的闭包是整个闭圆环

$$
 \{z\in\mathbb C:r_{\min}\le |z|\le r_{\max}\},\qquad
 0\le r_{\min}<r_{\max}.
$$

[`Member.annulus`](../../SolitonClassification/Branch/BranchAnnulus.lean) 直接使用实际位置函数。按弧长平移一个块使整条轨道旋转相应角度。可由平移实现的旋转角构成实数的加法子群，同时包含该转角和 $2\pi$。无理性排除离散情形，所以每个轨道点对应的整圆都在闭包中。模长在一个紧周期上取遍最小值和最大值之间的所有数。若模长恒定，支撑方程给出曲率恒定，与认证分支的非圆性矛盾。

这一条补足原说明中的手证。其他分支在同一旋转参数处是否闭合仍由各自的闭合判据决定。

### 重放具体证书

[`verify.py`](../../PitchLinuxFollowup/Branch/verify.py) 复核 [S1](../../../Completion.zh.md) 和本篇的 8 个模块。[稠密性](../../PitchLinuxFollowup/Branch/Density.json)、[能量](../../PitchLinuxFollowup/Branch/Cost.json)、[圆环](../../PitchLinuxFollowup/Branch/Annulus.json)分别记录声明、公理和文件哈希。已在独立目录从同一批公开证明文件重放，8 份编译产物的 SHA-256 和定理日志均与首次检查相同。

重放需要 Lean 4.33.1 和固定的 Mathlib 环境。将 `LEAN_PATH` 指向外部依赖。输入包括两次 [Q2](https://github.com/qumiha151-wq/lemniscate-stability-lean/actions/runs/44650976356) 和 [旋转分支](https://github.com/qumiha151-wq/lemniscate-stability-lean/actions/runs/44657378217)构建的原始 ZIP、合并分片的 `public` 目录和原 Linux48 的 `public_inputs` 目录。GitHub 的历史运行附件有保留期限。该回放使用留存的构建文件。

```sh
python verify.py --assembly rotating-full-candidate.zip --pitch actual-pitch.zip \
  --batch-lib merged/public --core-lib final48/public_inputs --out replay
```

输出目录须为新目录。若额外的 Mathlib 模块未安装在通常搜索路径中，可重复使用 `--overlay` 指定编译目录。普通工程中不依赖这些附件的那部分按下列方式复核。

## 复核

在 [SolitonClassification](../../lakefile.lean) 运行 `lake build SolitonClassification.Branch.BranchAnnulusAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 93 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Branch/BranchAnnulusAudit.lean)覆盖本次导入的 `SolitonClassification.Rotating.Branch` 中 143 个声明，其中 99 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
