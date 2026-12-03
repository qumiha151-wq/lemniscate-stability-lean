# Original Fourier input for all 181 Riccati intervals

Independent integer arithmetic reproduced all 3,258 registered Fourier input values on source intervals 46 through 226 inclusive. Each interval contributes nine trigonometric fields and each field contributes two numbers, the coefficient sum of its rounded center and the coefficient sum of its rounding error. The calculation reads 1,126,627 nonzero angular coefficients and 2,297,581 nonzero witness coefficients from the frozen archive. [Exact sums and input hashes](FourierRawReplayAll.json)

For a field with divisor $d$, grid $F=2^{42}$, and signed Cartesian input numerator $z$, the rounded integer is $a=\lfloor(2z+d)/(2d)\rfloor$. The verifier sums $|a|$ and $|z-ad|$ over both Cartesian coordinates with the time and space multiplicities of the quadrant. If the registered row denominator is $L$ and the registered center and error numerators are $c,e$, the two checks are $CL=cF$ and $EL=edF$. The receipt gives $C,E,d$ for each field. [Independent implementation](replay_all.py)

The all-interval result above is an external Python integer replay. The Lean development separately proves the general passage from these equalities to real trigonometric-field bounds for every phase. At commit `8835f837776b8a74590a744efef8bfed6d2febac`, published Lean proofs also compute the eighteen equalities directly from the raw integers on source intervals 224, 225 and 226. The three centered residual Fourier products per interval and the comparison with the evolving curve have their own verification records. [General Lean theorem](../../../Migration/FourierRawFields.lean) · [Intervals 224 and 225](Source224to225.md) · [Interval 226](Source226.md) · [Residual products and geometric inputs](CoefficientProof.md)

Run the following commands from this directory with Python and NumPy. The second command checks the original archive, the registered Lean rows and the complete receipt byte for byte.

```sh
python witness_archive.py --to FROZEN
python replay_all.py --inputs FROZEN --rows ../../../Migration --output FourierRawReplayAll.json --check
```
