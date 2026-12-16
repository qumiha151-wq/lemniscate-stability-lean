# A sharp spectral gap for the Bernoulli lemniscate

[中文导读](README.zh.md) · [Research note, XeLaTeX](LemniscateSpectrum.tex) · [Main theorem](LemniscateSpectrum/Theorem.lean) · [Source verification record](verification.json)

For the normalized free elastic flow at the $M$-fold Bernoulli lemniscate, the complex periodic $H^4$ realization on $L^2$ has a simple rotational kernel. Every spectral value with real part above $-1/4$ is a real eigenvalue with no generalized vector of rank two. The nonzero spectral gap satisfies

$$
 g(M)\ge c/M^2,\qquad M^2 g(M)\longrightarrow \pi^2D,\qquad c,D>0 .
$$

For large $M$, the leading pair of phases is $e^{\pm i\pi/M}$ for translation through **half** a traversal. The constant $D$ is an exact quotient of two boundary values in §10. All estimates are on a fixed cell. The reductions use ordinary differential equations, quadratic forms and finite translation sums. There is no frequency cutoff, interval mesh or spectral data file.

## Formal scope

* `Bernoulli.frame`, `Bernoulli.stationary` and `Bernoulli.complexification` connect the curve to the pointwise variation of the graph law.
* `Bernoulli.periodic_H4` uses the periodic integral representation with an $L^2$ fourth derivative. `Cell.spectrum_iff` equates failure of a bounded inverse on $L^2$ to existence of a classical periodic solution.
* `Bernoulli.physical_rotation`, `Bernoulli.simple`, `Bernoulli.real_edge`, `Bernoulli.uniform_bound` and `Bernoulli.spectral_stability` concern the actual spectrum. Prefix the names with `LemniscateSpectrum.`.
* The nonlinear theorem and the explicit finite-cover constants in the companion stability manuscript are separate. This directory builds independently of all other proofs in the repository.

## Reproduction

Use Lean 4.33.1 and the pinned mathlib revision in this directory. In a fresh checkout with elan and Git available, run these commands here.

```sh
lake exe cache get
lake build LemniscateSpectrum
lake env lean LemniscateSpectrum/Theorem.lean
lake env lean LemniscateSpectrum/AxiomAudit.lean
```

The last command checks all declarations under the project namespace. The allowed list contains only `propext`, `Classical.choice` and `Quot.sound`. The recorded run used direct invocations of Lean with cached dependencies and an empty output directory for this project's objects. It rebuilt all 22 local modules, including the audit and aggregate import. The audit reported 1,270 declarations. The [record](verification.json) includes a SHA-256 for each checked source file with LF line endings. The optional Python command `python verify_sources.py` compares local text to these hashes and checks the project import graph. It does not invoke Lean.

Compile `LemniscateSpectrum.tex` twice with XeLaTeX for the written proof. The local reading edition adds running headers and page numbers. The note addresses the spectral part of the stability question in [Miura and Wheeler, §1.2](https://arxiv.org/abs/2404.12619v3).
