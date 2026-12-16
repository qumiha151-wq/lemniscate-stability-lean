# A normal mode at the turns of a thin ellipse

[Chinese guide](README.zh.md) · [Proof in twelve sections](Focus.tex) · [Statement](../../Migration/Focus/Theorem.lean) · [Source manifest](verification.json)

This part of the Migration project studies a periodic mode problem for the auxiliary elastic phase equation. It uses the plane response in [WaveVariation](../../Migration/WaveVariation.lean) and a single traversal of a nondegenerate ellipse. It is independent of the finite trajectory data for the fourth-order migrating example.

For aspect ratio $0<\eta\le 1/10$, the rates in $|k|<2$ are zero, one and a simple normal rate between $1+\eta$ and $1+\eta+47\eta^2$. We use the sign convention $v=-ku$. The eigenvectors at one are precisely translations. For all aspect ratios, the normal energy has negative index three. A pair of real plane fields represents a complexified eigenvector. The Wronskian argument excludes nonreal eigenvalues and rules out a nontrivial Jordan chain at every real $k<4$.

## Lean entry points

The new namespace is `MigrationGeometry.Focus`. The source files are in [Migration/Focus](../../Migration/Focus).

| File | What it proves |
| --- | --- |
| [Inverse](../../Migration/Focus/Inverse.lean) | Two compatibility conditions, the kernel and an explicit periodic right inverse |
| [Uniform](../../Migration/Focus/Uniform.lean) | Pointwise and uniform estimates with a positive scalar majorant |
| [Parity](../../Migration/Focus/Parity.lean) | A quadratic bound for antipodal unit frames, and an improved bound for ellipses |
| [ThinTest](../../Migration/Focus/ThinTest.lean) | A uniform logarithmic estimate and a trial function with the correct first-order term |
| [Compactness](../../Migration/Focus/Compactness.lean) | Attainment and a rank-one uniqueness argument |
| [Spectrum](../../Migration/Focus/Spectrum.lean) | Optimal squared constant, isolated scalar mode and its thin limit |
| [Index](../../Migration/Focus/Index.lean) | Exact negative index on periodic continuously differentiable functions |
| [Coordinates](../../Migration/Focus/Coordinates.lean) | Scalar projection and reverse lift to the plane |
| [Theorem](../../Migration/Focus/Theorem.lean) | All small plane modes, reality and Jordan chains |

## Reproduction

From the directory containing `lakefile.lean` run

```sh
python Research/Focus/verify_sources.py
lake exe cache get
lake build Migration.Focus.AxiomAudit
```

The optional Python check compares the 38 local source files with the manifest, normalizing line endings and surrounding whitespace. Lean checks the theorems. The pinned versions are Lean 4.33.1 and the mathlib revision in the project manifest.

The recorded build used the Lean executable directly with a fresh output directory for all 38 project modules and precompiled mathlib. The [axiom check](../../Migration/Focus/AxiomAudit.lean) inspected 739 declarations in the new namespace. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. No trajectory files, native arithmetic certificates or floating point comparisons are needed for this result.
