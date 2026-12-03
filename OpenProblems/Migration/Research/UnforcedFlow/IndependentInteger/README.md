# Independent arithmetic for the migrating closed curve

The independent fixed-point calculation checks every one of the 454 time subintervals of the two-layer reference and compares 3312 frequency bands with the double-double calculation. With these source terms, the nonlinear comparison from the closed reference to the true free elastic flow gives an endpoint position error of at most $7068280288/10^{18}$. A separate spatial quadrature applied directly to the actual initial and final Fourier coefficients gives a true height separation of at least $10656253392307968/10^{18}$. The same rigid motion, rotation through $\pi$ followed by a vertical translation through $9/40$, puts the entire initial curve above the horizontal axis and the entire final curve below it. These supplementary calculations share the original geometric stability estimates. The fixed-point arithmetic and endpoint height integration are independent implementations. [Main proof](../CertifiedMigration.md) · [Fixed-point error estimates](IndependentIntegerMath.md) · [Computed bounds](independent_integer_full_manifest.json)

## Reproduction

Install the dependencies listed in the parent proof directory, keeping Python assertions enabled. From the directory containing this README, the following commands use the authenticated data archive described in the parent proof and a fresh working directory. Replace `FROZEN` and `STAGE` with the corresponding absolute paths. The first command copies and authenticates the archive. The second decodes the exact transcript of the 454 recomputed residual bounds. The third reruns the geometric comparison, the original endpoint enclosures, and the independent integration of both endpoints.

```sh
python independent_integer_audit.py stage --frozen FROZEN --stage STAGE
python decode_integer_transcript.py integer_bands.json
python independent_integer_audit.py finish --stage STAGE --transcript integer_bands.json
```

To recompute the transcript from the same two-layer polynomial coefficients, run these commands from the directory of this README. Each range releases the native FLINT workspace after every pair and resumes automatically from existing complete pairs. The ranges may be run sequentially on a machine with limited memory. Replace the transcript-based third command above by `python independent_integer_audit.py finish --stage STAGE`. The input and numerical-output hashes in the archived manifest refer to the original Windows run. A cross-platform replay can compare the certified numerical bounds directly. The original two-layer polynomials can also be regenerated from the public Chebyshev data using the parent proof's rebuild instructions.

```sh
python run_integer_range.py --data STAGE --start 0 --stop 25
python run_integer_range.py --data STAGE --start 25 --stop 50
python run_integer_range.py --data STAGE --start 50 --stop 227
```

The endpoint geometry uses the independently verified periodic primitive, including the Lean Simpson and chord bounds. Its companion directory provides both source programs. [Independent endpoint quadrature](../EndpointQuadrature/README.md) · [Physical heights from the integer-source tube](independent_integer_separation.json)
