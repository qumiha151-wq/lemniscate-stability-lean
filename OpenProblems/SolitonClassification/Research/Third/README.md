# A gap above the Bernoulli lemniscate

[English proof](Third.tex) · [中文说明](README.zh.md) · [Lean](../../SolitonClassification/Third/Theorem.lean) · [Verification](verification.json)

For the closed planar similarities of the free elastic flow, include all signed turning numbers, rotation parameters and traversal multiplicities. Write $U=L\int_0^L k^2\,ds$. The set of attained values strictly above $36\pi$ has a minimum $U_3$ satisfying

$$36\pi<U_3\le16\pi^2.$$

The proof combines [the first two levels](../../SolitonClassification/Minimum/Theorem.lean), [image rigidity](../../SolitonClassification/ImageRigidity/Theorem.lean) and [compactness of bounded returns](../../SolitonClassification/Preparation/Limits.lean). The argument uses the centered profile at dilation coefficient $15/8$ to recognize the image. The periods of a nonconstant immersed profile are isolated. This recovers the traversal count and proves local constancy of the energy at every return over $36\pi$.

* [Isolation](../../SolitonClassification/Third/Isolation.lean) gives local constancy without a canonical marking at the limit.
* [Spectrum](../../SolitonClassification/Third/Spectrum.lean) removes the second level, keeps bounded spectra compact, and proves the existence of the third attained minimum.
* [Theorem](../../SolitonClassification/Third/Theorem.lean) proves primitivity strictly below $16\pi^2$ and gives the energy gap as a statement about actual self-similar curves.

The upper bound comes from the twice-traversed circle. The value of $U_3$ and any primitive profiles attaining it are undetermined.

## Verification

Use Lean 4.33.1 with the pinned dependencies of this project.

```sh
python Research/Third/verify_sources.py
lake build SolitonClassification.Third.Audit
lake env python Research/Third/kernel_replay.py
```

The axiom audit covers 9,091 declarations including 65 under ClosedSimilarity.Third. All six new modules compiled without warnings. Two earlier modules have warnings. Independent kernel replay checked 10,195 safe entries in 539 modules and found zero project axioms. Seventeen duplicate proofs were rechecked under fresh names. Five compiler-generated recursive helpers were skipped.
