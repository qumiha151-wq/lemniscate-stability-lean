# Certified starting intervals

The input is the exact closed curve determined by `../ClosedAngleCandidate/closure500.angle.json`. Each row below certifies the genuine angular evolution up to normalized time ℓ⁴ from that same initial state. The decimals in the table are rounded for readability. The JSON files record the exact bounds as rational numbers.

| Time degree | Spatial cutoff | ℓ | Weighted angle error upper bound | Duhamel Lipschitz bound | Physical time lower bound |
|---:|---:|---:|---:|---:|---:|
| 4 | 2100 | 7/16384 | 1.3027714e-08 | 0.31464844 | 1.3037033e-10 |
| 5 | 1500 | 7/16384 | 1.6374967e-06 | 0.31706521 | 1.3037025e-10 |
| 6 | 1800 | 1/2048 | 6.8039598e-07 | 0.5881618 | 2.1502334e-10 |

The companion file `chain_snapshot.json` verifies **7 consecutive slabs** with ℓ = 7/16384. Their combined normalized time is 2.3324398e-13, their physical time coverage is at least 7.8406656e-10 to displayed precision, and the final weighted angular error is at most 5.0271049e-07 to displayed precision. The estimate can be applied at every intermediate time using its own slab's record.

To start a later slab, the verifier takes the midpoint of the preceding reference endpoint in each nonnegative mode and enforces conjugate symmetry in the negative modes. It adds the weighted Fourier distance from both sides of every interval coefficient to the new centre to the previous certified radius. The weight is the same across these steps. It accumulates the bounds on the absolute logarithmic scale change before integrating the physical clock. In particular, the radii concern one continuing true solution.

Run these commands in this folder using Python with python-flint. Compare results as exact rational numbers. The source digest in each output ties it to the same initial curve.

```sh
python first_angle_slab.py ../ClosedAngleCandidate/closure500.angle.json --output linear_replay.json
python high_order_slab.py ../ClosedAngleCandidate/closure500.angle.json --degree 4 --cut 2100 --ell 7/16384 --output first_replay.json
python consecutive_slabs.py ../ClosedAngleCandidate/closure500.angle.json consecutive_replay.json --steps 7 --degree 4 --cut 2100 --ell 7/16384
```

The full candidate migration requires a terminal position error strictly smaller than 0.01534468 near physical time 23.57. The bounds above cover the initial portion only.
