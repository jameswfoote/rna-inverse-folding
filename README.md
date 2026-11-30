# RNA Inverse Folding

**RNA inverse folding without prescribed bases is NP-complete in the Watson–Crick maximum-pair model**

James Foote · University of British Columbia · [ORCID 0009-0004-3841-8020](https://orcid.org/0009-0004-3841-8020)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24676173.svg)](https://doi.org/10.5281/zenodo.24676173)
[![License: CC BY 4.0](https://img.shields.io/badge/License-CC_BY_4.0-lightgrey.svg)](LICENSE)

This repository mirrors version 1.0.0 of the Zenodo record
[10.5281/zenodo.24676173](https://doi.org/10.5281/zenodo.24676173), published 30 November 2026.
The Zenodo record is the authoritative version. The manuscript, its LaTeX source, the verifier, and the
verification supplement here are byte-for-byte copies of the published files.

## Result

The manuscript proves that it is NP-complete to decide whether a pseudoknot-free target, given only as
a dot-bracket string, is the unique maximum-pair fold of some RNA sequence. Only Watson–Crick pairs
(A–U and C–G) are allowed and each scores one. Adjacent sites may pair, and the target prescribes no
bases. This addresses a formulation of the design problem posed by Condon
([2003](https://doi.org/10.1007/3-540-45061-0_2)).

The proof reduces from gap hypergraph coloring. Each hyperedge becomes a three-arm clause whose
designs encode a coloring in the relative letters of the arms. An integral-flow argument transfers any
competing clause fold, at every admissible arm length, to one of six finite 13,938-site
representatives. Separator pairs then keep independently designed clauses from interfering.

## Verification status

The proof is computer-assisted.

- **Finite calculations.** [`verification/verification.cpp`](verification/verification.cpp)
  reproduces the three finite checks cited in the manuscript. The six large interval certificates in
  the supplement are checked by a native C++ program.
- **Lean 4.** Lean checks the printed 93-site witness, the finite gate for every design of the 93-site
  clause, and individual transfer, separator, regional-decomposition and coloring lemmas. The gate
  theorems use Lean's native evaluator to check an LRAT refutation, so they also depend on
  `Lean.ofReduceBool` and `Lean.trustCompiler`. The other theorems use only Lean's standard axioms.
- **Not formalized.** Applying the transfer to every competing fold on the actual clause, assembling
  the global construction, and deriving the full NP-completeness theorem depend on the written proof.
  Independent peer review remains outstanding.

[`verification-supplement/README.md`](verification-supplement/README.md) states the trust
assumptions, and [`verification-supplement/review.md`](verification-supplement/review.md) identifies
which results are checked in Lean and which hypotheses the manuscript supplies.

## Contents

| Path | Contents |
| --- | --- |
| [`paper/rna-inverse-folding.pdf`](paper/rna-inverse-folding.pdf) | The seven-page manuscript. |
| [`paper/rna-inverse-folding.tex`](paper/rna-inverse-folding.tex) | Its complete LaTeX source. |
| [`verification/verification.cpp`](verification/verification.cpp) | A standalone C++17 verifier for the three finite calculations in the manuscript. |
| [`verification-supplement/`](verification-supplement/) | The Lean proofs, the gate refutation, six interval certificates, additional C++ checkers, generator scripts, the replay runner and its original transcript, and an internal review. Extracted from `zenodo/verification-supplement.zip`. |
| [`zenodo/`](zenodo/) | The published supplement archive and the published Zenodo README, unchanged. |
| [`SHA256SUMS`](SHA256SUMS) | SHA-256 digests of the five published files, listed against their paths in this repository. |
| [`CITATION.cff`](CITATION.cff) | Citation metadata. |
| [`LICENSE`](LICENSE) | Creative Commons Attribution 4.0 International. |

The main files in the supplement are:

| Path | Contents |
| --- | --- |
| [`README.md`](verification-supplement/README.md) | Replay commands and trust assumptions. |
| [`review.md`](verification-supplement/review.md) | The internal review of the finite-to-arbitrary-length argument and the scope of the Lean proofs. |
| `*.lean`, [`lakefile.toml`](verification-supplement/lakefile.toml), [`lake-manifest.json`](verification-supplement/lake-manifest.json), [`lean-toolchain`](verification-supplement/lean-toolchain) | The Lean 4 project, pinned to Lean 4.25.2 and Mathlib `c98ae54af00eaefe79c51b2b278361ca94e59bfb`. |
| [`Gate93.lean.lrat`](verification-supplement/Gate93.lean.lrat) | The LRAT refutation behind the 93-site gate. |
| `*.hcert.gz` | The six compressed interval certificates, named by their arm heights. |
| [`SixCertificate.cpp`](verification-supplement/SixCertificate.cpp), [`SixHamming.cpp`](verification-supplement/SixHamming.cpp) | The certificate checker and an independent Hamming-score calculation. |
| [`replay.py`](verification-supplement/replay.py), [`review-replay.log`](verification-supplement/review-replay.log) | The replay runner and the original transcript, including axiom reports and certificate-corruption controls. |
| `generate_*.py`, [`GateRivalsGenerate.py`](verification-supplement/GateRivalsGenerate.py), [`rivals.json`](verification-supplement/rivals.json), [`trim_gate_lrat.py`](verification-supplement/trim_gate_lrat.py) | Generators for the supplied Lean data files. |

## Verify file integrity

From the repository root:

```sh
shasum -a 256 -c SHA256SUMS
```

The Zenodo record also lists an MD5 checksum for each file. To confirm that the supplement directory
matches the published archive:

```sh
tmp=$(mktemp -d)
unzip -q zenodo/verification-supplement.zip -d "$tmp"
diff -r "$tmp" verification-supplement && echo "Extracted files match the archive."
rm -rf "$tmp"
```

Run this before building in `verification-supplement/`, since a build adds a `.lake/` directory there.

## Reproduce the finite calculations

You need a C++17 compiler. The largest table uses about 780 MB.

```sh
cd verification
c++ -O3 -std=c++17 verification.cpp -o verify
./verify
```

The verifier finds 72 branch words, 1,968 triples that pass the pair projections, and 96 designs of the
93-site clause, 16 for each nonconstant sign pattern. It checks that the printed witness has a unique
optimum of 33 pairs. For each of the six 13,938-site representatives it computes a unique optimum of
4,521 pairs using two independent recurrences. A successful run ends with `All three checks passed.`

## Replay the Lean proofs and certificates

You need [elan](https://github.com/leanprover/elan), Git, Python 3, and a C++17 compiler compatible with
GCC or Clang, on macOS or Linux (including WSL). The first cache retrieval needs network access.

```sh
cd verification-supplement
lake exe cache get
python3 -B replay.py --also-finite
```

The runner checks for Lean 4.25.2 and the pinned Mathlib revision. It recompiles every Lean module in a
fresh temporary directory, prints each theorem's axioms, and checks the serialized gate refutation. With
`--also-finite` it also runs both C++ checks on all six arm orders. A successful run ends with
`Replay complete.` Omit `--also-finite` to run only the Lean checks. The supplement's README explains
how to use an existing Lean installation. Compare the output with
[`review-replay.log`](verification-supplement/review-replay.log).

## Citation

Please cite the Zenodo record. GitHub's "Cite this repository" button reads [`CITATION.cff`](CITATION.cff).

```bibtex
@misc{foote2026rna,
  author    = {Foote, James},
  title     = {{RNA} inverse folding without prescribed bases is {NP}-complete in the {Watson--Crick} maximum-pair model},
  year      = {2026},
  month     = nov,
  publisher = {Zenodo},
  version   = {1.0.0},
  doi       = {10.5281/zenodo.24676173},
  url       = {https://doi.org/10.5281/zenodo.24676173}
}
```

## License

All files in this repository are released under the
[Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/) license,
which is the license of the Zenodo record. See [`LICENSE`](LICENSE). Lean, Mathlib, and the other
dependencies that Lake downloads during a build are not part of this repository and keep their own
licenses.
