# Kernel axiom audit

Lean reported dependencies for 23 distinct declarations in 22 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `NullSec.Grass.instIsProbabilityMeasureGrassmannian` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSec.Grass.map_rotate_grassmannian` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSec.band_source` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSec.corollary_1_6_i` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSec.corollary_1_6_ii` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSec.dimH_grassmannian` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSec.except_core` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSec.exists_kernel` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSec.exponent` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSec.flag_null` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSec.measurableSet_null` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSec.no_null_of_rect` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSec.pair_tendsto_zero` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSec.point_core` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSec.proposition_1_4` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSec.reduce` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSec.sharp_theorem_1_3` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSec.slice` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSec.small_core` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSec.theorem_1_2` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSec.theorem_1_3` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSec.theorem_1_5` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSec.theorem_1_5_consequence` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
