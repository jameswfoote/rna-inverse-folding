# Proof and certificate supplement

James Foote · University of British Columbia

These files accompany *RNA inverse folding without prescribed bases is NP-complete in the Watson–Crick maximum-pair model*. The [internal review](review.md) documents the finite-to-arbitrary-length argument and the scope of the Lean proofs. The universal application of the local transfer, the assembly of the full reduction, and the end-to-end complexity theorem remain to be formalized. Independent human peer review is outstanding.

## Run the checks

Extract all files from this supplement into the same directory. From that directory on macOS or Linux (including WSL), use Elan, Git, Python 3 and a C++17 compiler compatible with GCC or Clang. The committed Lake manifest pins Mathlib and its dependencies.

```sh
lake exe cache get
python3 -B replay.py --also-finite
```

The runner checks for Lean 4.25.2 and Mathlib revision `c98ae54af00eaefe79c51b2b278361ca94e59bfb`. It rebuilds the Lean proofs, checks the gate refutation, then runs both native checks on all six arm orders. A successful run ends with `Replay complete.`. Omit `--also-finite` for the Lean checks alone. To use an existing installation, set `LEAN` to the Lean executable and `RNA_LEAN_PACKAGES` to the absolute path to its Lake packages directory. `CXX` selects the C++ compiler.

The outer release includes a separate `verification.cpp` that reproduces the three finite calculations cited in the manuscript. Its build and run commands appear in the paper and the source header.

## What is checked

- Lean checks the [printed 93-site witness](Witness93.lean), the [universal finite gate](GateDesign93.lean), and structural lemmas including [integral transfer allocations](FlowHall.lean) and [regional decomposition](Regions.lean). The gate proof applies Lean's LRAT soundness theorem to the [serialized refutation](Gate93.lean.lrat). Its native evaluation adds `Lean.ofReduceBool` and `Lean.trustCompiler` to the foundational axioms for that result. [Gate proof](GateDecision.lean)
- The exact seed and rivals can be regenerated from the [witness generator](generate_witness.py), the [ordered rival list](rivals.json), the [rival generator](GateRivalsGenerate.py) and the [gate-data generator](generate_gate_data.py). Their Lean outputs are supplied.
- The [original review transcript](review-replay.log) records axiom reports, the earlier three-program manuscript run, and deliberate certificate corruption tests. Its rejections document the expected outcomes for damaged certificates.

## Interval certificates

The six `.hcert.gz` files are named by their three arm heights. [SixCertificate.cpp](SixCertificate.cpp) decodes each table and checks interval upper bounds against the target score. Lean proves the [compression rules](CompressedCertificate.lean). The concrete table comparisons run in C++. [Expected certificate results](six_certificate_results.txt)

An independent [Hamming-score calculation](SixHamming.cpp) maximizes the number of pairs first and the number of mismatching dot-bracket symbols second. Each arm order gives 4,521 pairs and zero mismatches. [Expected scores](six_hamming_results.txt)
