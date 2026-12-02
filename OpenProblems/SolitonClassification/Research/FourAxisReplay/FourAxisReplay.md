# Four returning arcs and their real shooting maps

The [four two-inflection profiles](../TwoInflectionProfiles/TwoInflectionProfiles.md) have respective signed turning numbers (1,-1,2,-2). This package reconstructs all integer Taylor steps needed to certify their actual shooting roots inside Lean. It uses the separate classification project. The geometric count of intersections in the four original examples continues to have a rigorous Arb proof in the linked directory.

| Turning | Centre steps | Broad steps including moving endpoint | Max-norm parameter radius | Contraction plus normalized centre shift, rounded upward |
|---:|---:|---:|---:|---:|
| 1 | 761 | 761 | (2^{-30}) | 0.001992 |
| −1 | 871 | 871 | (2^{-32}) | 0.003435 |
| 2 | 1102 | 1102 | (2^{-35}) | 0.063812 |
| −2 | 1208 | 1208 | (2^{-36}) | 0.034543 |

For each row, the maximum norm is over initial displacement, initial curvature and half-arc length. The centre trace uses order 26, and the broad trace uses order 20 for the state and both initial-value derivatives. The last broad step uses an interval of lengths. The third column of the shooting derivative uses the actual terminal vector field. All four rows have a strict contraction margin. The remaining source verification for each row consists precisely of arithmetic on its separate centre and broad fragments.

The classification root imports four verified `root_of_blocks` implications. They take the arithmetic fragments as hypotheses. The conclusions assert the existence and local uniqueness of an actual root, the specified total turning, a closed physical expanding profile and its pure-normal geometric flow. Each of the eight first fragments (four centre and four broad) was independently kernel checked. The table reports exact-integer replay of the entire trajectories. The package does not claim a completed end-to-end kernel audit of every long trajectory. [Example of the physical conclusion](../../SolitonClassification/AxisRootProfile0.lean) · [First row's chain assembly](../../SolitonClassification/AxisRootBlocks0.lean)

## Reproduce one or all four rows

From this directory, run the following command with Python 3 and an unused output directory. The generator uses only the standard library. It compares all 233 Lean source files against their independently recorded SHA-256 hashes. The optional `--install` flag adds generated modules in the classification project's existing module directory so Lake can resolve their imports. Existing files with different contents cause the installation to stop.

```sh
python replay.py four-axis-output --install
cd ../..
lake build SolitonClassification.AxisClosedExpander0
```

Replace the final digit with 1, 2 or 3 for the other three rows. Each target imports its own complete set of independent arithmetic fragments. The final declaration in each module, `actual_closed_expander`, has no trajectory or numerical hypothesis. Checking that declaration requires its full transitive import graph. The generated source text uses Lean kernel reduction for arithmetic and prints a theorem-axiom report. The checked-in files under this directory include the exact bounds and digests for reproducing every module.
