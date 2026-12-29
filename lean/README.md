<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked the proofs. | Passed |
| nanoda | An independent kernel checked the exported proofs of the main theorems. | Passed |
| Comparator | The theorems that are proved are exactly the ones stated in the comparison file. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_null_sections_affine_planes/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# For Almost Every k-Plane of Codimension m ≤ j, the Points of a Fixed Compact Set on Parallel Slices of Zero j-Dimensional Measure Have Dimension at Most m+j, and This Is Sharp
<!-- version 1.00 - State what is proved, how the statements are written and how to check them. -->

Dave Goel · The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_null_sections_affine_planes).

Let `K` be a compact set in `ℝ^(m+k)`, and let `1 ≤ j < k` and `m ≥ 1` be integers. For a `k`-dimensional linear subspace `V` the section of `K` through `x` is `K ∩ (x + V)`. It is null if its `j`-dimensional Hausdorff measure is zero. "Almost every `V`" refers to the rotation-invariant probability measure on the Grassmannian `G(m+k,k)`. The distance of two subspaces is the operator norm of the difference of the orthogonal projections onto them.

## What is proved

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1.2 | `NullSec.theorem_1_2` | If `j ≥ m` or `k ≤ 2j`, then for almost every `V` the points of `K` on null sections by translates of `V` form a set of Hausdorff dimension at most `m + j`. |
| Theorem 1.3 | `NullSec.theorem_1_3` | For all `1 ≤ j < k`: the points `x` of `K` for which the subspaces `V` with a null section through `x` form a set of dimension greater than `mk - j` form a set of dimension at most `m + j`. |
| Proposition 1.4 | `NullSec.proposition_1_4` | For all `m ≥ 1` and `1 ≤ j < k` there is a compact set `K` of dimension `m + j` such that for almost every `V` all sections through points of `K` are null. |
| Theorem 1.5 | `NullSec.theorem_1_5` | If `m ≤ j` and `0 < δ < 1`, then the subspaces `V` for which the points of `K` on null sections form a set of dimension greater than `m + j + δ` form a set of dimension at most `mk - (j - m) - γ`, with `γ = δ/(m+j)` for `m ≥ 2` and `γ = δ²/(m+j)` for `m = 1`. |
| Theorem 1.5, consequence | `NullSec.theorem_1_5_consequence` | If `m ≤ j`, then the subspaces `V` for which the points of `K` on null sections form a set of dimension greater than `m + j` form a set of dimension at most `mk - (j - m)`. |
| Corollary 1.6 (i) | `NullSec.corollary_1_6_i` | Let `2 ≤ k < n` with `k = 2` or `k = n - 1`, and let `K` be a compact set in `ℝⁿ`. For almost every `V` the points of `K` on sections of zero length form a set of dimension at most `n - k + 1`. |
| Corollary 1.6 (ii) | `NullSec.corollary_1_6_ii` | Let `2 ≤ k < n`, and let `K` be a compact set in `ℝⁿ`. The points `x` of `K` for which the subspaces `V` with `K ∩ (x + V) = {x}` form a set of dimension greater than `k(n-k) - 1` form a set of dimension at most `n - k + 1`. |

These seven statements are the ones in the [comparison file](RegistryChallenge.lean). The library also proves [two remarks of the introduction](NullSections/Paper/Remarks.lean): `G(m+k,k)` has dimension `mk`, and the bound of Theorem 1.3 is attained.

No result of the literature is assumed. The slicing estimate of Hong, Liang and Shen is [proved in the library](NullSections/Slice.lean), in the form that the proofs use. Frostman's lemma and the uniformization theorem of Jankov and von Neumann are proved in the [third-party files](THIRD_PARTY.md) that are included.

## How the statements are written

All definitions stand in [one file](NullSections/Defs.lean). Hausdorff measure `μH[j]` and Hausdorff dimension `dimH` are Mathlib's. The normalization of `μH[j]` does not matter here, because the statements ask only whether a measure is zero. The measure on `G(n,k)` is the image of the Haar probability measure of the orthogonal group `O(n)`. Lean proves that it is [a probability measure and invariant under rotations](NullSections/Grass/Grassmannian.lean).

## What is not in Lean

The main results of Section 1 are proved in full. Many intermediate results of the paper are in Lean only in the form that the main theorems use, and the [claim map](CLAIM_MAP.tsv) describes each form. The main differences are:

- Lemma 2.1: only the last statement, that a null section projects to a set of zero volume.
- Lemma 2.2: the test measures are concentrated on the points with null sections. That each is carried by a compact subset of these points is not in Lean.
- Proposition 3.1: only that test measures on null sections vanish if the boxes have small mass. The bound for the boxes has a parameter `θ` and follows from (3.1) in the case of the invariant measure. The rate in part (i) and the printed form of part (ii) are not in Lean.
- Lemmas 4.1 and 5.3: only that certain Gaussian averages tend to zero. The continuous density is not constructed.
- Lemma 6.1: only its use for measures on the matrices of the planes.

The results that the paper reports from the literature and from private correspondence, for example the known cases of the conjecture of Yuming He, are not formalized, and the conjecture itself is not stated in Lean. The proofs do not use them.

Several steps are proved in another way than in the paper. The [guide](WHAT_TO_READ.md) describes the differences, and the claim map leads from the paper's statements to the Lean theorems.

## How to verify

Install [Lean](https://lean-lang.org/install/) through `elan`. Then run in this folder:

```sh
scripts/check.sh
```

The script fetches Mathlib's compiled files, builds everything from the sources and checks the axioms. Its last line is `PASS Build, source scan and mapped declaration audit.` To compare the statements with the proved theorems, run afterwards:

```sh
PATH="$(lean --print-prefix)/bin:$PATH" lake comparator
```

It ends with `Your solution is okay!`. The first part of the line lets Lake find nanoda, which comes with Lean.

Copyright (C) Dave Goel 2026–now. All rights reserved for the new Lean files and documentation. Third-party files keep their own terms. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE).
