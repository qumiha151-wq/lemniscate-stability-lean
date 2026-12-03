# Fourier source intervals 200–226 and the recorded digit widths

The Lean kernel checks eighteen rational Fourier input values on each of the 24 new source intervals 200 through 223. The four archived arrays contain 110,314 nonzero complex coefficients on those intervals. Each check uses the original time and space indices, both signed integer coordinates and the registered derivative order, denominator and grid. Together with intervals 224–226, the 27 consecutive records supply 486 kernel-checked input identities. [Previous three intervals](Source224to225.md) · [Grouped source records](../../../Migration/FourierBatch200to226.lean) · [Kernel audit](Source200to223Verification.json)

The grouped theorem identifies the exact registered table slice as `(allRows.drop 154).take 27` and proves that its source indices run consecutively from 200 through 226. Each of its records carries the four actual coefficient arrays and a proof for all nine fields. The archive manifest and the full independent integer replay are available for every source interval. [Certified source structure](../../../Migration/FourierCertifiedSource.lean) · [All-interval integer replay](FourierRawReplay.md)

For any certified registered source, the three centered residual polynomials in common units $40F^4$ have coefficient weight strictly below $2^{8b}/2$, where $b$ is that row's recorded 23- or 24-byte width. The proof multiplies the actual Fourier weights of the nine raw fields, then compares the resulting expressions with the registered row bound. Since any one real or imaginary coefficient is bounded by the full weight, this gives the strict digit bound for signed recovery. The exact products and the comparison with the evolving curve have separate proofs. [Width transfer](../../../Migration/RiccatiRawWidthTransfer.lean) · [Registered byte widths](../../../Migration/RiccatiProductWidths.lean)

Intervals using packed input store up to 80 integer quadruples per word block, with the low bits holding the first coefficient. The two indices are unsigned, and each Cartesian coordinate stores its magnitude and sign by the rule $a\mapsto 2a$ for $a\ge0$ and $a\mapsto-2a-1$ otherwise. The generator decodes every word back to the original array before export. Lean decodes the same words, checks the integer center and error sums in groups of up to 640 coefficients, and transfers those sums to the definitions used for the real fields. [Packed input decoder](../../../Migration/FourierPackedData.lean) · [Group sum identity](../../../Migration/FourierPackedCounts.lean) · [Integer-to-real transfer](../../../Migration/FourierArithmeticTransfer.lean)

For example, after restoring `FROZEN`, run the following from this directory to compare one packed source, one explicit-list source and the grouped registration with the published files.

```sh
python source_rows_bulk.py --source 200 --inputs FROZEN --rows ../../../Migration --output ../../../Migration --report-directory . --partitioned --check
python source_rows.py --source 223 --inputs FROZEN --output ../../../Migration --report-directory . --check
python source_batch.py --first 200 --last 226 --output ../../../Migration --check
```
