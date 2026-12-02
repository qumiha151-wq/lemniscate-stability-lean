# Exactly closed constant-speed initial data for the numerical migration test

The free elastic flow is tested by comparing the minimum height of a later slice with the maximum height of an earlier slice. These data use entire closed immersed curves. A positive verified gap for the true evolving curve would answer the half-plane migration question.

## Constant-speed input

A periodic Fourier angle of degree 500, plus a uniquely defined correction in two of its low modes, gives an exactly closed analytic initial immersion of constant material speed 8. The correction from the stored dyadic centre has weighted Fourier norm at most 579 × 10⁻¹⁰⁰. The file `ClosedAngleInput.md` gives the contraction argument, the strip estimates and the quadrature proof.

| Numerical formulation | Nodes | Pseudotime | Physical time | Terminal vertical gap |
| --- | ---: | ---: | ---: | ---: |
| Tangent angle | 6144 | 4.62279572851 | 23.56641099 | +0.0153693609 |
| Tangent angle | 8192 | 4.62279572851 | 23.56645238 | +0.0153698839 |
| Cartesian position | 6144 | 4.62279572851 | 23.56678996 | +0.0153503226 |
| Cartesian position | 8192 | 4.62279572851 | 23.56665078 | +0.0153553131 |

The true initial maximum in equiarclength mean-zero coordinates lies between 0.221488163698 and 0.221498412084. A dyadic Fourier polynomial frozen from the numerical terminal height has an exact global minimum at least 0.236843095616. The rigorous gap between this fixed reference and the true initial curve is +0.0153446835 to the displayed precision. The exact rational lower bound is stored in `closure500_endpoint.json`.

The unresolved step is a bound on the true PDE terminal height relative to the frozen terminal polynomial. A uniform height error strictly smaller than that exact lower bound would prove strict separation. The initial closure proof, numerical agreement and integer terminal-polynomial enclosure leave this time-evolution estimate open.

## Lower-degree Cartesian inputs

Each alternative specifies the material velocity by two zero-mean trigonometric polynomials. The two real coordinate arrays have cosine and sine coefficients with one common denominator and overall scale 8. Integrating the velocity gives an exactly closed input. The normalized squared speeds and fixed terminal references are checked using integer arithmetic.

| Input | Degree | Denominator | Normalized speed squared lower bound | High-resolution angular gap | Cartesian gap on dense spatial mesh | Exact initial-to-frozen gap lower bound, rounded down |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `fitted_border_116` | 116 | 2^22 | 0.009701715 | +0.0049054086 (6144 nodes) | +0.0048731981 (6144 nodes) | 0.004834974 |
| `fitted_low_160` | 160 | 2^22 | 0.028127627 | +0.0101642070 (6144 nodes) | +0.0101797258 (6144 nodes) | 0.010133939 |

The Cartesian alternative files have their own time targets and height origins. Each row compares initial and terminal heights within a single trajectory. Positions evolve under the Cartesian method. The independent angular method advances the tangent angle and reconstructs height from the scale, tangent and mean. Both methods use Fourier spatial discretization and exponential time stepping. Pseudotime in these programs is the normalized arclength time multiplied by the fourth power of the initial arclength scale.

## Reproduce

Use Python 3 with NumPy, SciPy and python-flint. Run the following commands in this directory. The first command verifies the fixed geometric quantities and the angle-closing near-root. The remaining commands recompute numerical trajectories.

```sh
python check_compact_evidence.py
python explicit_angle_replay.py closure500 repeated_angle --cases angular,6144,.03 angular,8192,.02
python explicit_angle_replay.py closure500 repeated_position --cases cartesian,6144,.03 cartesian,8192,.025
python angle_endpoint_snapshot.py closure500 closure500_support repeated_endpoint --n 8192 --step .025 --nodes 32768
python precision_replay.py fitted_border_116 repeated_116 --cases 6144,.03
python snapshot_enclosure.py fitted_border_116 repeated_116_snapshot --n 6144 --step .034 --nodes 16384
python precision_replay.py fitted_low_160 repeated_160 --cases 6144,.03
python snapshot_enclosure.py fitted_low_160 repeated_160_snapshot --n 6144 --step .034 --nodes 16384
```

SHA-256 hashes of the supplied files are listed in `checksums.json`.
