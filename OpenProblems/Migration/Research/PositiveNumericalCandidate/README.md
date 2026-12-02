# A numerical candidate for whole-curve migration under the free elastic flow

The early slice is the Fourier immersion in `free_zero3.curve.json`. A positive numerical gap means the minimum height of the computed later slice exceeds the maximum height of the initial slice. The material coordinate ranges over the entire closed curve. The initial curve has turning number zero in the numerical arclength reconstruction.

## Independent forward computations

| Formulation | Nodes | Pseudotime | Physical time | Vertical gap |
| --- | ---: | ---: | ---: | ---: |
| Tangent angle | 6144 | 4.6230998072 | 23.7036053 | +0.004997303 |
| Tangent angle | 8192 | 4.6230998072 | 23.7036263 | +0.004994138 |
| Cartesian position | 6144 | 4.6230998072 | 23.7040379 | +0.004925733 |
| Cartesian position, best sampled time in the search window | 8192 | 4.6323009916 | 23.7201074 | +0.005178218 |

Pseudotime equals the equiarclength time multiplied by the fourth power of the initial arclength scale. Both formulations integrate the changing physical clock. The Cartesian method advances the two position coordinates. The angular method advances the tangent angle and reconstructs height from the tangent, arclength scale and mean height. Both use Fourier discretization in space and exponential Runge–Kutta time stepping.

## Exact statements and the remaining PDE estimate

The material velocity has two trigonometric-polynomial components with rational coefficients, zero constant term and overall scale 8. Closure follows by integration through one period. Exact integer convolution gives normalized squared speed at least 0.999998429228, proving immersion.

The terminal height polynomial stored in `frozen_zero3_snapshot.json` has dyadic coefficients. The certified lower bound for its minimum minus the true initial maximum is +0.004891006. Integer arithmetic and interval bounds between spatial nodes prove this assertion for that fixed polynomial.

The true free elastic flow at the selected time still needs an error bound against the frozen height polynomial. The replay data and exact polynomial check do not supply that estimate. The existence of a migrating free elastic flow therefore remains unproved by this package.

## Reproduce

Use Python 3 with NumPy and SciPy. From this directory run

```sh
python check_frozen_pair.py free_zero3 frozen_zero3_snapshot
python precision_replay.py free_zero3 recomputed_angles --cases 6144,0.026 8192,0.018
python terminal_gap_profile.py free_zero3 recomputed_profile --n 8192 --step 0.031
python snapshot_enclosure.py free_zero3 recomputed_snapshot --n 6144 --step 0.032 --nodes 32768
```

The profile file records the material locations and heights of every sampled terminal well throughout the time window. `manifest.json` records SHA-256 digests of the supplied files.

The initial supporting-point normal velocities can also be reproduced with python-flint installed. Run `python support_velocity.py free_zero3.curve.json --output recomputed_initial_velocity.json`.
