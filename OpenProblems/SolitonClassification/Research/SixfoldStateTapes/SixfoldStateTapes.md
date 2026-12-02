# A closed noncircular sixfold expander from a kernel-checked shooting root

Use the expansion coefficient one and angular velocity zero. Start the arclength system with curvature `k₀`, derivative zero, support coordinates `p = −d` and `q = 0`, and tangent angle zero. At arclength `L`, require the derivative of curvature and the tangential support coordinate to vanish and the tangent angle to equal `π/6`. Reflecting at the two normal seams gives a closed curve of length `12L`. Its tangent makes one full positive turn. Signed curvature takes both signs, and the curve generates a solution of the free elastic flow under time-dependent dilation and tangential reparametrization.

The parameter triple has exactly one root within sup-norm distance `2⁻¹⁸` of `(2.721011746495837, 2.3996269478895877, 2.5176639590121384)`. Assertions of uniqueness in this result concern this shooting box.

The theorem [exists_sixfold_expander](../../SolitonClassification/SixfoldClosedExpander.lean) includes the exact total turning, the pure-normal evolution and its length law. Its proof uses two independent 336-step state traces, one for the center and one for the full box. Each state has six coordinates on the common integer mesh `10²⁸`. The [center enclosure](../../SolitonClassification/SixfoldCenterTrajectory.lean) bounds the residual. The [full-box enclosure](../../SolitonClassification/SixfoldBroadTrajectory.lean) establishes the interior margin throughout the integration interval.

The first two columns of the parameter derivative start along the support and curvature input directions. The [variable-time endpoint proof](../../SolitonClassification/SixfoldActualColumns.lean) composes 335 fixed steps of the actual differential of the flow in each direction, then encloses the last step at every duration allowed by the box. The [duration column](../../SolitonClassification/SixfoldTimeColumn.lean) follows from the differential equation at the endpoint. The three columns satisfy the entrywise bounds used in the previously verified contraction theorem.

Every fixed-mesh arithmetic equality in the state and variational traces uses Lean kernel reduction. Building the cumulative classification target checks the enclosures together with the differential equation, contraction, reflection and evolution theorems. The accompanying verification JSON records the source and compiled-object digests, direct dependency digests and cumulative axiom audit.

From the `OpenProblems/SolitonClassification` project directory, use the pinned Lean toolchain to build the theorem and then run the cumulative audit.

```shell
lake build SolitonClassification.SixfoldClosedExpander
lake build SolitonClassification.AxiomAudit
```

The earlier [five-profile study](../TwoInflectionProfiles/TwoInflectionProfiles.md) gives an independent Arb certificate of embeddedness and twelve simple inflections for this sixfold profile. The existence theorem here uses kernel-checked arithmetic throughout. A classification of all closed similarity profiles remains open.
