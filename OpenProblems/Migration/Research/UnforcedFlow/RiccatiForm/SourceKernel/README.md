# Replaying the original Fourier data

Each source can be checked independently in the Migration project. The standalone generator reads the angular and witness arrays from the frozen numerical archive, verifies their SHA-256 digests against the pinned manifest, and writes one Lean module. It requires Python 3 with NumPy. The Lean proof checks its integer candidates, identifies the signed Fourier sums, and proves the periodic integral estimate. The authoritative completion record is the successful Lean build for that source.

From the Migration project root, choose the restored archive directory and the relevant source. For example, source 150 uses closed integer literals to limit the cost of re-evaluating a large product.

```sh
python Research/UnforcedFlow/RiccatiForm/SourceKernel/shared_matrix.py 150 --inputs /path/to/restored --output Migration --compact --standalone --memo
lake build Migration.FourierSharedMatrix150
```

The archive directory contains `frozen_manifest.json`, `cheb_adapt.json`, `cheb_adapt.npz`, `riccati_path.json`, and `riccati_path_witnesses/s150.npz`. The manifest digest is `1b13663f65226ea8434123b97722b38871325c244c452019842bc8c4b6641773`. Supply the matching witness files for additional source numbers. The input range runs from 46 through 226.

For dense rows, `--blocked` replaces `--compact` and groups the original coefficients into blocks of at most 128 for the raw mass, error, and spatial-sum identities. The `--memo` option proposes integer literals for the larger field and matrix expressions. Each literal's equality to its defining expression is independently proved inside Lean. Multiple source numbers can be passed to the generator together and their modules passed to a single Lake build. Compile heavier rows sequentially on memory-constrained machines.
