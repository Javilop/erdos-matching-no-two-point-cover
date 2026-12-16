# Scope and third-party notices

Javi Lopez offers the original software in this repository under the
[MIT License](LICENSE), including the original Lean and Python source
files. The manuscript, notes and original standalone numerical material
are covered by [CC BY 4.0](LICENSE-DATA) where applicable. These licenses
apply to the respective parts. The terms of third-party works are preserved.

## Compression lemmas

[Reduccion.lean](formal/Reduccion.lean) adapts the left-compression argument
of [Daniel-Antoniu Bence-Muk](https://github.com/bence-muk/erdos-matching-k3/blob/ba22d9910ec26a587a12d1aea72563448c012127/lean/LeanVerifier/Solved/Erdos1020R4K3.lean).
The excerpt uses a narrower import list and minor proof edits. The upstream
[MIT license and copyright notice](formal/LICENCIA-Bence-Muk.txt) are included.

## Formal Conjectures

[Enunciado.lean](formal/Enunciado.lean) extracts three definitions from
[Finite.lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean)
and [1020.lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1020.lean).
Copyright 2026 The Formal Conjectures Authors. The upstream material
is provided under the [Apache License 2.0](formal/LICENCIA-Formal-Conjectures.txt).
This project combines the definitions in a new file, changes the surrounding
imports and adds local proofs. The original source files and their open
statements are not distributed as proofs. [cotejar.py](formal/cotejar.py)
checks the three definitions against the pinned revision.

## Spectral estimates and ordinary matching number two

The development [Three disjoint sets and the two extremal families](https://github.com/wispiANt/lean-proofs/tree/028de0c3269198abdcb8d6b70db9da5092fbee82/erdos-matching-three) by wispiANt, commit `028de0c3269198abdcb8d6b70db9da5092fbee82`, supplies modules in [formal/EMC](formal/EMC) under its [Apache 2.0 license](formal/EMC/LICENSE). The upstream version proves the ordinary maximum and classifies equality. The article credits its mathematical argument, including the adaptation of the complementary square method of Iarovikova et al.

[provenance.json](provenance.json) gives the SHA-256 of each upstream Lean file used and marks modified files. Changes include the port to Lean 4.33.1, allowing a nonzero deficit in the estimates, new parameters in the square calculation, and new exact sign checks. Each changed upstream file includes a modification notice. The files with names beginning `HM` implement additional lemmas for the restricted problem. Changes to files derived from this project are distributed under the same Apache 2.0 terms. The exposition of the inherited spectral estimates in the manuscript is adapted from [the accompanying mathematical write-up](https://github.com/wispiANt/lean-proofs/blob/028de0c3269198abdcb8d6b70db9da5092fbee82/erdos-matching-three/informal-proof.md), with notation, density, hypotheses, proofs and numerical checks adapted to the restricted problem. Upstream material retains its Apache 2.0 terms.

This distribution also carries the [license](formal/EMC/Upstream/LICENSE) and [notice](formal/EMC/Upstream/NOTICE) of Lean Pool as supplied in the upstream tree. Credit remains with the respective authors. The notice lists other projects as part of the original upstream notice.

## Other dependencies and sources

The Lean toolchain and Mathlib dependencies are obtained separately.
Their license terms remain in effect. The revisions are recorded in
[lean-toolchain](formal/lean-toolchain) and [lake-manifest.json](formal/lake-manifest.json).
External papers and repositories are cited in the [manuscript](paper.pdf).
The comparison scripts use independent calculations. They do not grant rights
in third-party sources or imply endorsement.
