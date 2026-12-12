# Generated Laurent witnesses

[QuarterWordEnergies.lean](../../Migration/QuarterWordEnergies.lean) fixes all
four arrays in the [quadratic test](QuarterQuadratic.md). The resulting
theorem **solution_of_three_energies** requires only three explicit
finite comparisons for its numerical input.

## Construction

The [generator](../../Migration/QuadraticWordEngine.lean) reads the existing
archive and builds candidate arrays by integer arithmetic. It packs the
two Cartesian components of each spatial row in separate integers with
176 bits between consecutive coefficients. It multiplies at the target
time indices, retaining the positive spatial frequencies and reconstructing
the negative frequencies by conjugation.

The [elaborator](../../Migration/QuadraticWordData.lean) emits ordinary
closed lists of integer literals in groups of at most 128 entries.
The construction needs no auxiliary input files. All mathematical tests
are applied to the emitted arrays. This separates the algorithm that
proposes candidates from the kernel proofs of their properties.

The lists for [$U$](../../Migration/QuadraticWordU.lean),
[$Q$](../../Migration/QuadraticWordQ.lean),
[$m$](../../Migration/QuadraticWordM.lean) and
[$R$](../../Migration/QuadraticWordR.lean) each contain eleven time rows.
The first row represents a constant in the time phase. The remaining rows
carry cosines, so a nonzero time frequency receives half the amplitude of
its cosine. Spatial frequencies occur in conjugate pairs, including the
two equal contributions at spatial frequency zero.
The four lists use denominators $2^{53},2^{41},2^{41},2^{20}$ in this
convention.

## Checked inequalities

The kernel scans all 44 rows and verifies the time indices, spatial
intervals and sums of the integer majorant
$2(|a|+|b|)-\min(|a|,|b|)$.
[QuadraticWordBounds](../../Migration/QuadraticWordBounds.lean) translates
these tests to the actual Laurent series. In particular, $U,Q,R$ are
supported on $|j|\le10,\ |n|\le5400$. The primitive witness $Q$ has
vanishing spatial mean and $m$ is supported on spatial index zero.
The sum of the moduli of the coefficients of $R$ satisfies
$$
 M(R)\le42964040/2^{20}<42 .
$$

The three remaining energy tests are **firstEnergy**, **secondEnergy**
and **thirdEnergy**. The independent [integer computation](quadratic_test.py)
provides numerical evidence for the comparisons. Their proofs in Lean
remain separate work. The current tracking theorem concerns the first
four windows only.
