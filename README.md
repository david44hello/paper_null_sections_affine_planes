# For Almost Every $k$-Plane of Codimension $m\le j$, the Points of a Fixed Compact Set on Parallel Slices of Zero $j$-Dimensional Measure Have Dimension at Most $m+j$, and This Is Sharp

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/WGRGV.WVLCV  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25748852  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25748851

## Abstract

Let $K\subset\mathbb{R}^{m+k}$ be a compact set, where $m\ge1$, and let $1\le j<k$ be integers. For a $k$-dimensional linear subspace $V$, consider the points $x\in K$ for which the section $K\cap(x+V)$ has zero $j$-dimensional Hausdorff measure. We prove that for almost every $V$ the set of these points has Hausdorff dimension at most $m+j$, whenever $j\ge m$ or $k\le 2j$. The bound $m+j$ is sharp. For $j\ge m$ and $0<\delta<1$ we also bound the Hausdorff dimension of the set of all $V$ for which this dimension is greater than $m+j+\delta$. In the opposite order, where the point is fixed first, we prove a result for all $1\le j<k$: outside a set of points $x$ of dimension at most $m+j$, the subspaces $V$ for which $K\cap(x+V)$ has zero $j$-dimensional measure form a set of dimension at most $mk-j$, while the space of all $V$ has dimension $mk$. For $j=1$ the bound $m+1$ is the value that Yuming He conjectured, and obtained for $k=2$ and for $m=1$, for almost every $V$ and the smaller set of points $x$ that are alone in $K$ on $x+V$. In general that conjecture remains open. The proofs compare projected measures with their translates and averages parallel to the projected sections, and do not use a Kakeya maximal estimate.

## Contents

- `paper/null_sections_affine_planes_v1.pdf`: the paper (v1, 18 pages).
- `paper/null_sections_affine_planes_v1.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization of all main results of version 1 (start with [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md)).
- `LICENSE` and `NOTICE`: copyright terms and third-party notices.
- `SHA256SUMS`: checksums of the files.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_null_sections_affine_planes/tree/main/lean

All main theorems of version 1 (Theorems 1.2, 1.3, 1.5 and its consequence, Proposition 1.4, and Corollary 1.6(i)–(ii)) are proved in [`lean/`](lean/) using only Lean's three standard axioms, with no external results assumed, and checked with `lake comparator` and nanoda. See [`lean/README.md`](lean/README.md) for the statement table and verification instructions, [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for a guide to the proof, and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the paper-to-Lean map.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved for the new Lean files and documentation. Third-party files keep their own license terms; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_null_sections_affine_planes/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_null_sections_affine_planes/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 10:25:58 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982146** (`2026-12-29 10:37:27 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_null_sections_affine_planes/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_null_sections_affine_planes/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (84 files: `lean/` formalization) | RFC 3161 (DigiCert): `2026-12-29 15:32:40 UTC` (verified) | Bitcoin (OpenTimestamps): Pending confirmation (submitted `2026-12-29 15:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
