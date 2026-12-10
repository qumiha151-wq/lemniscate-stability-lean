# Scalar square certificates for the first 92 physical half-intervals

The 46 certificates compare the functions $P=29K^4/16+W^2/2$ with the original early envelopes. For each archived source, the file contains a real trigonometric polynomial $H$, a rational number $B$, the exact coefficient sum of $P+H^2-B$, and the resulting reserve under the smaller of the two physical envelopes. For the archived angle polynomial $\theta$ and the original rational clock $c$, the fields are $K=c\,\partial_x\theta$ and $W=c^2\,\partial_x^2\theta$ at spatial angle $x$. Since $H$ is real, $P\le B+\|P+H^2-B\|$ at every pair of real Fourier phases. The norm used in the file sums the absolute values of both Cartesian components of every Fourier coefficient.

The proposals use transforms to choose integral coefficients for $H$. The replay reads the stored coefficients, constructs the two derivative fields directly from the pinned original angle array and its rational clock, and multiplies the Gaussian-integer polynomials by exact arithmetic. It checks both original half-interval envelopes. The smallest exact reserve over the full collection is at least 0.12687232, on source 30. The geometric transfer requires a reserve of $1/100$. The elapsed time of the reference path and the evolution of its comparison errors require further estimates.

From the Migration project directory, with Python and NumPy available, run the following command. The archive directory contains `frozen_manifest.json`, `cheb_adapt.json`, `cheb_adapt.npz` and `riccati_path.json`.

```sh
python Research/UnforcedFlow/RiccatiForm/EarlySquare/replay_witnesses.py --archive /path/to/restored --rows Migration/RiccatiCertifiedRows.lean --packet Research/UnforcedFlow/RiccatiForm/EarlySquare/EarlySquareBank.json
```

Append source numbers to check a subset. The optional `GMP_LIBRARY` environment variable selects an installed GMP shared library. Python integer multiplication also supports the replay. The per-source Lean files and their audited entry points are listed in the accompanying verification report. [Integer word and coefficient weight](../../../../Migration/FourierEarlySquareWord.lean) · [Genuine curvature on the physical circumference](../../../../Migration/FourierEarlyChart.lean)
