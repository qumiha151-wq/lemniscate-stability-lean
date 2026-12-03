# Integer Fourier input on source interval 226

The raw nonnegative Fourier quadrant contains 940 nonzero complex angular coefficients and 545 nonzero coefficients in each of three witness fields. The Lean modules store their original integer real and imaginary parts and time/space frequency indices. [Input hashes and dimensions](FourierSource226Inputs.json)

From these four arrays Lean computes the first three spatial derivatives of the angular polynomial and orders zero and one of all three witness polynomials. For all nine fields it recomputes the coefficient sum of the rounded center and the coefficient sum of its rounding error. All 18 rational values agree with the entries of `sourceRows09`. [Nine fields and matrix bound](../../../Migration/FourierSource226Bounds.lean)

Each spatial derivative contributes multiplication by $ikq/p$, with $p/q=18741/4096$. Rounding takes place on the positive spatial half of each cosine time mode. The negative spatial mode is its complex conjugate after both frequency signs are reversed. Their real Fourier contributions agree pointwise, including when the imaginary numerator is exactly halfway between two grid points. The theorem `rawField_values` identifies the generated functions with the exact and rounded cosine series at every pair of phases. [Reflected coefficients and bounds](../../../Migration/FourierRawFields.lean) · [Fourier series identities](../../../Migration/FourierRawSeries.lean)

The matrix bound for this interval requires three bounds for the rounded residual polynomials. Those bounds are supported by the [independent coefficient products](CoefficientProof.md). The other source intervals and the geometric comparison with the evolving curve have separate verification records.

Restore the frozen input directory using the instructions in [the coefficient proof](CoefficientProof.md). The following command checks the published Lean files and input manifest against the archive.

```
python source_rows.py --source 226 --inputs FROZEN --output ../../../Migration --report-directory . --check
```

Use an interval number from 46 through 226 and omit `--check` to generate its inputs and five Lean modules. [Kernel verification](Source226Verification.json)
