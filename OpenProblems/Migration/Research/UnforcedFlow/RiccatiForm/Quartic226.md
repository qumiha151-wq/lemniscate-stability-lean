# The quartic residual on source interval 226

The target `MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.exact_top_integer`
states the following equality for the two components of `topConcrete`.

```lean
norm 192 16 topConcrete.1 + norm 192 16 topConcrete.2 =
  Source226.certifiedRow.norm0
```

The integer on the right is 2120707497892171393001110840513799843188367496376.
The real-component sum is 1128303045573311491321301762412736851625085740536.
The imaginary-component sum is 992404452318859901679809078101062991563281755840.

The stride between time frequencies is 777. Each input field uses a shift of
7878 before the products. The output shift is 31512. With 192 bits per digit,
each component occupies 65536 signed digit positions.

The five `Top*Field` modules calculate the Gaussian integer for each of the
eleven nonnegative time frequencies from the archived Lean input arrays.
They prove that summing the time-reflected strips gives the corresponding
`fieldPack` value.

The eight `Top*Group*` modules check 32 sums of absolute coefficients. Each
module contributes four consecutive blocks of 4096 digits. In these proofs
`centeredWords%` elaborates the decimal input to an ordinary natural-number
literal. The kernel checks each digit sum by reduction. The `Top*Join`
modules combine the blocks using the proven identity `readNorm_join_shift`
and the digit bound `joined_words_lt`.

`TopRealSource` and `TopImagSource` compare the result of the quartic
arithmetic on the five fields with the two concatenated digit strings.
`TopConcreteNorm226` uses those equalities to obtain the target sum. The
independent FLINT product in `make_words.py` supplies candidate digits.
The source-to-digit equalities establish their mathematical provenance.

For a completed build, `verify_receipts.py` rehashes every Lean source and
object in the dependency path, compares the logs, and checks the axiom
report for the final theorem. This certificate concerns the quartic entry
on the single source interval 226.
