# Four returning arcs and their real shooting maps

The [four two-inflection profiles](../TwoInflectionProfiles/TwoInflectionProfiles.md) have respective signed turning numbers (1,-1,2,-2). This package reconstructs all integer Taylor steps needed to certify their actual shooting roots inside Lean. It uses the separate classification project. The geometric count of intersections in the four original examples continues to have a rigorous Arb proof in the linked directory.

| Turning | Centre steps | Broad steps including moving endpoint | Max-norm parameter radius | Contraction plus normalized centre shift, rounded upward |
|---:|---:|---:|---:|---:|
| 1 | 761 | 761 | (2^{-30}) | 0.001992 |
| −1 | 871 | 871 | (2^{-32}) | 0.003435 |
| 2 | 1102 | 1102 | (2^{-35}) | 0.063812 |
| −2 | 1208 | 1208 | (2^{-36}) | 0.034543 |

For each row, the maximum norm is over initial displacement, initial curvature and half-arc length. The centre trace uses order 26, and the broad trace uses order 20 for the state and both initial-value derivatives. The last broad step uses an interval of lengths. The third column of the shooting derivative uses the actual terminal vector field. All four rows have a strict contraction margin. The four `root_of_blocks` implications transfer a center chain and a broad chain to existence and local uniqueness of the physical root, total turning, geometric closure, and a pure-normal free-elastic evolution.

## End-to-end kernel results

The classification entry imports the following physical theorems, each checked with all its arithmetic hypotheses discharged. A final moving-time cell follows the listed fixed broad cells.

- Turning +1: `761` center cells and `760` broad cells. [Lean theorem](../../SolitonClassification/AxisClosedExpander0.lean) · [Object and dependency hashes](Profile0Verification.json)
- Turning -1: `871` center cells and `870` broad cells. [Lean theorem](../../SolitonClassification/AxisClosedExpander1.lean) · [Object and dependency hashes](Profile1Verification.json)
- Turning +2: `1102` center cells and `1101` broad cells. [Lean theorem](../../SolitonClassification/AxisClosedExpander2.lean) · [Object and dependency hashes](Profile2Verification.json)
- Turning -2: `1208` center cells and `1207` broad cells. [Lean theorem](../../SolitonClassification/AxisClosedExpander3.lean) · [Object and dependency hashes](Profile3Verification.json)

The installer accepts the original exact polynomial arithmetic and the checked shared-state Taylor certificate for broad cells. It also checks packed coefficient certificates for center and broad cells against the regenerated shooting trace. All variants prove the same cell statements.

## Reproduce one or all four rows

From this directory, run the following command with Python 3 and an unused output directory. The generator uses only the standard library. It compares all 233 Lean source files against their independently recorded SHA-256 hashes. The optional `--install` flag adds generated modules in the classification project's existing module directory so Lake can resolve their imports. Existing files with different contents cause the installation to stop.

```sh
python replay.py four-axis-output --install
cd ../..
lake build SolitonClassification.AxisClosedExpander0
```

Replace the final digit with 1, 2 or 3 for the other three rows. Each target imports its own complete set of independent arithmetic fragments. The final declaration in each module, `actual_closed_expander`, has no trajectory or numerical hypothesis. Checking that declaration requires its full transitive import graph. The generated source text uses Lean kernel reduction for arithmetic and prints a theorem-axiom report. The checked-in files under this directory include the exact bounds and digests for reproducing every module.
