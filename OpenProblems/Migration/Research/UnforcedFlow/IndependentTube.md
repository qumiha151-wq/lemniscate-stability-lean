# Independent scalar replay of the migrating trajectory

The checker recomputes the comparison integrals on all 454 intervals with 128-bit Arb arithmetic. It uses exact rational clock boundaries and the pointwise curvature bound for the length estimate. It takes the geometric source loads, Riccati rates, curvature allowances, and local smoothing bounds of the full certificate as inputs. The largest fractions of the available bounds in this computation are below 0.001470 for curvature, 0.002478 for its gradient and 0.000000336 for log length. The terminal displacement is below 6.942e-9. A separate calculation checks the initial root transfer by exact dyadic arithmetic and bounds terminal curvature over the full spatial circle.

From this folder, after the main replay has created its numerical work directory, run the following commands with python-flint and NumPy installed.

~~~
python recompute_terminal_tube.py --inputs /path/to/work --out independent_full_tube.json
python reference_checks.py --inputs /path/to/work --out reference_checks.json
~~~

The mathematical theorem and construction of the numerical inputs are in [CertifiedMigration.md](CertifiedMigration.md) and its [rebuild guide](README.md). The [summary](IndependentTubeSummary.json) includes hashes of the scalar inputs and of the full original archive.
