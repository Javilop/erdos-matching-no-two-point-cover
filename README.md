# Families with matching number two and no two-point cover

**Javi Lopez · 16 December 2026** · [Paper](paper.pdf) · [Lean statements](formal/MainFK.lean) · [Axiom reports](formal/Axiomas.txt) · [Attribution](THIRD-PARTY-NOTICES.md)

This repository treats the case $s=2$ of the Hilton–Milner-type question in
[Frankl and Kupavskii, Conjecture 3](https://arxiv.org/abs/1607.06122)
and [Conjecture 2 of their companion paper](https://arxiv.org/abs/1607.06126).
The question is related to [Erdős Problem #1020](https://www.erdosproblems.com/1020).
The additional covering restriction is essential. The general Erdős matching conjecture is outside the scope of this result.

## The result

Take a family of distinct $r$-element subsets of an $n$-element set, with $r\ge 2$ and $n\ge 3r$.
Assume it contains two disjoint members, contains no three pairwise disjoint members, and, for each pair of points, contains a member avoiding both points.

The exact maximum is obtained as follows.

| Range | Maximum | Construction |
|---|---|---|
| $n=3r$ | $\binom{n-1}{r}$ | Omit one point and take the complete layer. |
| $(r,n)=(2,7),(3,10),(3,11),(4,13),(4,14),(5,16)$ | $\binom nr-\binom{n-5}r-5\binom{n-5}{r-1}$ | Take all sets containing at least two of five fixed points. |
| All other pairs in the domain | $\binom nr-\binom{n-2}r-\binom{n-r-2}{r-1}+1$ | Take the exceptional-set family described below. |

Choose two distinct points $b,c$ and an $r$-set $E$ avoiding both. Take every set through $b$, every set through $c$ meeting $E$, and $E$ itself. For $r\ge4$ in the last row, every maximizer is of this form. There are $n(n-1)\binom{n-2}r$ labelled maximizers there. We give the equality cases at $n=3r$ as well. The two last constructions tie at $(2,8)$ and $(3,12)$.

The same maximum holds if the disjoint pair is optional. For example, among nine-sets on 28 points with no three disjoint members, 3,758,042 sets force a two-point cover. A family of 3,758,041 may have no such cover.

## Checking the statements

Open [formal/MainFK.lean](formal/MainFK.lean). The namespace is `Three.FK`.

| Declaration | What it checks |
|---|---|
| `conjecture_three_s_two` | Upper bound in terms of the three constructions, with matching number at most two and the cover condition written out. |
| `maximum_exact` | Exact maximum with matching number exactly two, using the extremal-number and matching definitions from Formal Conjectures. |
| `maximum_restricted` | Exact maximum with matching number at most two. |
| `boundary` | Both directions of the equality characterization at $n=3r$. |
| `extremizers` and `labelled` | Both directions of the equality characterization and the count in the last row for $r\ge4$. |
| `example16`, `example17`, `example22`, `example25`, `example28`, `example31` | Six exact values on the transition layers. |

The condition without a two-point cover means that every subset of at most two points is disjoint from some member. [MatchingTwo.lean](formal/MatchingTwo.lean) transfers the optimum to the condition with a disjoint pair. [Enunciado.lean](formal/Enunciado.lean) contains the three extracted definitions. The matching condition uses a family of distinct members.

## Comparing with the original conjecture

[CheckConjecture.lean](review/CheckConjecture.lean) gives a separate statement of the case $s=2$ of [Conjecture 3](https://arxiv.org/abs/1607.06122). The index $i$ runs through **every** integer from $2$ to $r$. The family $A_i$ consists of the $r$-sets meeting the initial $3i-1$ points in at least $i$ points. The comparison proves that the optimum for matching number exactly two and covering number at least three equals the maximum over all these families and the Hilton–Milner construction. The notation uses $r$ for the original paper's $k$.

* [Comparison statement and axiom checks](evidence/rebuild/CheckConjecture.txt) and [kernel replay](evidence/rebuild/CheckConjecture-replay.txt).
* [The 13 main declarations](evidence/rebuild/main-results.txt) and [all 2,237 module records from a second local build](evidence/rebuild/build.json).
* [Six altered numerical conclusions rejected by Lean](evidence/rebuild/negative-controls.txt). The separate integer checker tests two corruptions of each of the 34 certificates.

Run `python3 -B review/check.py` from the root to check the release hashes, module records, provenance flags, 957 numerical examples, definitions, and the integer certificates. The `--offline` flag omits the online definition comparison. The examples illustrate the transitions. The proof for every $n$ and $r$ is in Lean.

## Reproducing the proof

Python 3.11 or later is sufficient for the integer checks and source generation. Run from the repository root. No optimizer or third-party Python library is needed.

```bash
sha256sum -c SHA256SUMS
python3 -B check.py -j 2
python3 -B formal/cotejar.py
python3 -B prepare.py
python3 -B prepare.py --check
python3 -B ci/lean_ci.py plan
```

On macOS, `shasum -a 256 -c SHA256SUMS` works for the first command. The cross-check of the definitions downloads two files from the pinned revision. For an offline comparison pass a directory containing those files as `python3 -B formal/cotejar.py /path/to/definitions`.

* [check.py](check.py) verifies the 34 compressed integer certificates on 14 finite layers. For each file it also checks rejection of an invalid index and a sign error. This check is independent of the Lean generator and only checks the finite inequalities.
* [prepare.py](prepare.py) reconstructs the 2,118 generated Lean files from those tables. It verifies all 2,237 source digests against [verification.json](verification.json). The generated files are excluded from Git. Allow space for roughly 635 MiB of source plus build objects and the Lean libraries.
* [formal/EMC/HMThreshold.lean](formal/EMC/HMThreshold.lean) proves the bound at $3r+1$ for every $r\ge10$. [InductAll.lean](formal/InductAll.lean) gives the extension. [SpineHM.lean](formal/SpineHM.lean) and [Point22.lean](formal/Point22.lean) supply the remaining pieces assembled in [MainFK.lean](formal/MainFK.lean).

To build locally, use Lean and Lake through elan, with the toolchain and Mathlib version pinned to 4.33.1. In a clean checkout after `prepare.py`, use the following commands.

```bash
cd formal
lake exe cache get
LEAN_NUM_THREADS=2 lake build +MainFK
lake env leanchecker -v MainFK
cp ../review/CheckConjecture.lean .
lake env lean -o CheckConjecture.olean CheckConjecture.lean
lake env leanchecker -v CheckConjecture
```

The computation is substantial. The [manual GitHub Actions workflow](.github/workflows/lean.yml) uses the pinned libraries, compiles all project modules from source, splits the finite certificates across jobs, and collects only objects produced in that run. It checks all axiom reports, replays five modules including the final result, then attempts six incorrect conclusions and requires their rejection. The project can be checked directly with the workflow without running the local Lake commands.

## Verification and credits

Lean 4.33.1 checked the proof locally. The first build produced 145 distinct axiom reports, including the 13 declarations in MainFK. All 13 main declarations use only `propext`, `Classical.choice` and `Quot.sound`. Kernel replay succeeded on EMC.HMThreshold, DiagonalLink, SpineHM, Point22 and MainFK. Six altered numerical conclusions failed as expected.
The [evidence directory](evidence/) contains local logs. The SHA-256 files identify the sources and data. A successful build establishes the formal statements in the stated definitions. Mathematical interpretation and priority require separate review.

[wispiANt](https://github.com/wispiANt/lean-proofs/tree/028de0c3269198abdcb8d6b70db9da5092fbee82/erdos-matching-three) proved the ordinary result in all ranks. This work reuses and adapts parts of that proof for the stronger covering restriction. [provenance.json](provenance.json) identifies upstream modules and changes. The article and [third-party notices](THIRD-PARTY-NOTICES.md) give the sources, including Frankl and Kupavskii, Bence-Muk, Iarovikova et al., Svyable, Formal Conjectures and Lean Pool.

The work used OpenAI Codex for proof development, certificate search, code, formalization and writing under the direction of Javi Lopez. Original code is distributed under [MIT](LICENSE). Original manuscript and data are covered by [CC BY 4.0](LICENSE-DATA), subject to the upstream terms in [the notices](THIRD-PARTY-NOTICES.md).
