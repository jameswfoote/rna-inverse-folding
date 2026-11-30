# RNA inverse folding without prescribed bases is NP-complete in the Watson–Crick maximum-pair model

James Foote · University of British Columbia · Preprint, November 28, 2026

The [paper](rna-inverse-folding.pdf) presents a computer-assisted proof for pseudoknot-free structures with unit-score Watson–Crick pairs and zero minimum span. The target specifies no bases. To rebuild the paper from its [complete LaTeX source](rna-inverse-folding.tex), run `tectonic rna-inverse-folding.tex`.

## Reproduce the finite computations

Compile and run the [standalone verifier](verification.cpp) with a C++17 compiler. Its largest table uses about 780 MB.

```sh
c++ -O3 -std=c++17 verification.cpp -o verify
./verify
```

The verifier finds 96 designs for the 93-site clause. It checks the printed witness and computes the unique optimum of 4,521 pairs for each of the six 13,938-site representatives using two independent recurrences. A successful run ends with `All three checks passed.`.

## Review the proof

The argument that six finite checks suffice is in Section 3. It takes a hypothetical competing fold at any arm lengths satisfying the stated margin and constructs a distinct competitive fold on the corresponding finite representative. This implication is what extends the computation to unbounded lengths.

The [verification supplement](verification-supplement.zip) contains the Lean proofs, gate refutation, six interval certificates, additional C++ checkers and an internal review. Extract it into an empty folder. Its `README.md` gives replay commands and trust assumptions. Its `review.md` identifies the results checked in Lean and the hypotheses supplied by the manuscript.

**Verification status.** Lean checks individual transfer, separator and coloring lemmas. Applying the transfer to every competing fold on the actual clause, assembling the global construction, and deriving the full NP-completeness theorem still depend on the written proof. The six large certificate tables are checked in C++. The review was conducted during development. Independent peer review remains outstanding.
