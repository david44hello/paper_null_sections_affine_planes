-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Main
public import NullSections.Sharp

/-!
# The main results

Theorem numbers as in version 1 of the paper. `E n` is Euclidean `n`-space, `Gr n k` the Grassmannian with the
operator norm distance of the orthogonal projections, `grassmannian n k` its rotation-invariant probability
measure, and `nullSet j K V` the set of the points `x ∈ K` with `μH[j] (K ∩ (x + V)) = 0`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace NullSec

/-- **Theorem 1.2.** Let `m ≥ 1` and `1 ≤ j < k` be integers with `j ≥ m` or `k ≤ 2j`, and let `K ⊂ ℝ^{m+k}` be
compact. For almost every `k`-dimensional linear subspace `V` of `ℝ^{m+k}`, the points `x ∈ K` for which the section
`K ∩ (x + V)` has zero `j`-dimensional Hausdorff measure form a set of Hausdorff dimension at most `m + j`. -/
theorem theorem_1_2 (m k j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) (h : m ≤ j ∨ k ≤ 2 * j)
    {K : Set (E (m + k))} (hK : IsCompact K) :
    ∀ᵐ V ∂grassmannian (m + k) k (Nat.le_add_left k m),
      dimH {x | x ∈ K ∧ μH[j] (planeSection K V.1 x) = 0} ≤ m + j := by
  have key : ∀ (n : ℕ) (hn : n = k + m) (hkn : k ≤ n) (K : Set (E n)), IsCompact K →
      ∀ᵐ V ∂grassmannian n k hkn, dimH (nullSet j K V.1) ≤ m + j := by
    rintro n rfl hkn K hK
    have h1 := ae_dimH_le m k j hm hj hjk h hK
    have h2 : ENNReal.ofReal ((m : ℝ) + j) = (m : ℝ≥0∞) + j := by
      rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
    rwa [h2] at h1
  exact key (m + k) (Nat.add_comm m k) _ K hK

/-- **Theorem 1.3.** Let `m ≥ 1` and `1 ≤ j < k` be integers, and let `K ⊂ ℝ^{m+k}` be compact. Consider the points
`x ∈ K` for which the `k`-dimensional linear subspaces `V` such that `K ∩ (x + V)` has zero `j`-dimensional Hausdorff
measure form a set of Hausdorff dimension greater than `mk - j`. These points form a set of Hausdorff dimension at most
`m + j`. -/
theorem theorem_1_3 (m k j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) {K : Set (E (m + k))}
    (hK : IsCompact K) :
    dimH {x | x ∈ K ∧ ENNReal.ofReal ((m : ℝ) * k - j) <
      dimH {V : Gr (m + k) k | μH[j] (planeSection K V.1 x) = 0}} ≤ m + j := by
  have key : ∀ (n : ℕ) (hn : n = k + m) (K : Set (E n)), IsCompact K →
      dimH {x | x ∈ K ∧ ENNReal.ofReal ((m : ℝ) * k - j) <
        dimH {V : Gr n k | μH[j] (planeSection K V.1 x) = 0}} ≤ m + j := by
    rintro n rfl K hK
    have h1 := dimH_points_le m k j hm hj hjk hK
    have h2 : ENNReal.ofReal ((m : ℝ) + j) = (m : ℝ≥0∞) + j := by
      rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
    rwa [h2] at h1
  exact key (m + k) (Nat.add_comm m k) K hK

/-- **Proposition 1.4.** For all integers `m ≥ 1` and `1 ≤ j < k` there is a compact set `K ⊂ ℝ^{m+k}` of Hausdorff
dimension `m + j` such that, for almost every `k`-dimensional linear subspace `V`, the section `K ∩ (x + V)` has zero
`j`-dimensional Hausdorff measure for every `x ∈ K`. -/
theorem proposition_1_4 (m k j : ℕ) (_hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) :
    ∃ K : Set (E (m + k)), IsCompact K ∧ dimH K = m + j ∧
      ∀ᵐ V ∂grassmannian (m + k) k (Nat.le_add_left k m),
        ∀ x ∈ K, μH[j] (planeSection K V.1 x) = 0 := by
  have key : ∀ (n : ℕ) (hn : n = k + m) (hkn : k ≤ n), ∃ K : Set (E n), IsCompact K ∧
      dimH K = m + j ∧ ∀ᵐ V ∂grassmannian n k hkn,
        ∀ x ∈ K, μH[j] (planeSection K V.1 x) = 0 := by
    rintro n rfl hkn
    obtain ⟨K, hK, hd, hV⟩ := sharp m k j hj hjk
    exact ⟨K, hK, by rw [hd]; push_cast; rfl, hV⟩
  exact key (m + k) (Nat.add_comm m k) _

/-- **Theorem 1.5.** Let `1 ≤ m ≤ j < k` be integers, let `K ⊂ ℝ^{m+k}` be compact, and let `0 < δ < 1`. Consider the
`k`-dimensional linear subspaces `V` for which the points `x ∈ K` such that `K ∩ (x + V)` has zero `j`-dimensional
Hausdorff measure form a set of Hausdorff dimension greater than `m + j + δ`. These subspaces form a set of Hausdorff
dimension at most `mk - (j - m) - γ`, where `γ = δ/(m+j)` if `m ≥ 2` and `γ = δ²/(m+j)` if `m = 1`. -/
theorem theorem_1_5 (m k j : ℕ) (hm : 1 ≤ m) (hmj : m ≤ j) (hjk : j < k) {K : Set (E (m + k))}
    (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    dimH {V : Gr (m + k) k | ENNReal.ofReal ((m : ℝ) + j + δ) <
        dimH {x | x ∈ K ∧ μH[j] (planeSection K V.1 x) = 0}} ≤
      ENNReal.ofReal ((m : ℝ) * k - ((j : ℝ) - m) -
        if m = 1 then δ ^ 2 / ((m : ℝ) + j) else δ / ((m : ℝ) + j)) := by
  have key : ∀ (n : ℕ) (hn : n = k + m) (K : Set (E n)), IsCompact K →
      dimH {V : Gr n k | ENNReal.ofReal ((m : ℝ) + j + δ) < dimH (nullSet j K V.1)} ≤
        ENNReal.ofReal ((m : ℝ) * k - ((j : ℝ) - m) -
          if m = 1 then δ ^ 2 / ((m : ℝ) + j) else δ / ((m : ℝ) + j)) := by
    rintro n rfl K hK
    exact dimH_except_le m k j hm hmj hjk δ hδ hδ1 hK
  exact key (m + k) (Nat.add_comm m k) K hK

/-- **Theorem 1.5, the consequence.** Let `1 ≤ m ≤ j < k` be integers and let `K ⊂ ℝ^{m+k}` be compact. Consider the
`k`-dimensional linear subspaces `V` for which the points `x ∈ K` such that `K ∩ (x + V)` has zero `j`-dimensional
Hausdorff measure form a set of Hausdorff dimension greater than `m + j`. These subspaces form a set of Hausdorff
dimension at most `mk - (j - m)`. -/
theorem theorem_1_5_consequence (m k j : ℕ) (hm : 1 ≤ m) (hmj : m ≤ j) (hjk : j < k)
    {K : Set (E (m + k))} (hK : IsCompact K) :
    dimH {V : Gr (m + k) k | (m : ℝ≥0∞) + j <
        dimH {x | x ∈ K ∧ μH[j] (planeSection K V.1 x) = 0}} ≤
      ENNReal.ofReal ((m : ℝ) * k - ((j : ℝ) - m)) := by
  have hsub : {V : Gr (m + k) k | (m : ℝ≥0∞) + j <
      dimH {x | x ∈ K ∧ μH[j] (planeSection K V.1 x) = 0}} ⊆
      ⋃ l : ℕ, {V : Gr (m + k) k | ENNReal.ofReal ((m : ℝ) + j + 1 / ((l : ℝ) + 2)) <
        dimH {x | x ∈ K ∧ μH[j] (planeSection K V.1 x) = 0}} := by
    intro V hV
    have h2 : ENNReal.ofReal ((m : ℝ) + j) = (m : ℝ≥0∞) + j := by
      rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
    have hV' : ENNReal.ofReal ((m : ℝ) + j) <
        dimH {x | x ∈ K ∧ μH[j] (planeSection K V.1 x) = 0} := by rw [h2]; exact hV
    obtain ⟨r, hr0, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hV'
    have hr : (m : ℝ) + j < r := (ENNReal.ofReal_lt_ofReal_iff'.1 hr1).1
    obtain ⟨l, hl⟩ := exists_nat_gt (1 / (r - (m + j)))
    refine mem_iUnion.2 ⟨l, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hr2⟩
    have hpos : 0 < r - (m + j) := by linarith
    have h3 : 1 / ((l : ℝ) + 2) ≤ r - (m + j) := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos] at hl
      nlinarith
    linarith
  refine (dimH_mono hsub).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun l ↦ ?_
  have hl : (0 : ℝ) < 1 / ((l : ℝ) + 2) := by positivity
  have hl1 : 1 / ((l : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  refine (theorem_1_5 m k j hm hmj hjk hK _ hl hl1).trans (ENNReal.ofReal_le_ofReal ?_)
  have : 0 ≤ if m = 1 then (1 / ((l : ℝ) + 2)) ^ 2 / ((m : ℝ) + j) else
      1 / ((l : ℝ) + 2) / ((m : ℝ) + j) := by split_ifs <;> positivity
  linarith

/-- **Corollary 1.6 (i).** Let `2 ≤ k < n` be integers with `k = 2` or `k = n - 1`, and let `K ⊂ ℝⁿ` be compact. For
almost every `k`-dimensional linear subspace `V` of `ℝⁿ`, the points `x ∈ K` for which `K ∩ (x + V)` has zero length,
that is, zero one-dimensional Hausdorff measure, form a set of Hausdorff dimension at most `n - k + 1`. -/
theorem corollary_1_6_i (n k : ℕ) (hk : 2 ≤ k) (hkn : k < n) (h : k = 2 ∨ k = n - 1)
    {K : Set (E n)} (hK : IsCompact K) :
    ∀ᵐ V ∂grassmannian n k hkn.le,
      dimH {x | x ∈ K ∧ μH[1] (planeSection K V.1 x) = 0} ≤ ((n - k + 1 : ℕ) : ℝ≥0∞) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
  have h1 := theorem_1_2 m k 1 (by omega) le_rfl (by omega) (by omega) hK
  have h2 : ((m + k - k + 1 : ℕ) : ℝ≥0∞) = (m : ℝ≥0∞) + (1 : ℕ) := by
    rw [Nat.add_sub_cancel]; push_cast; rfl
  rw [h2]
  simpa only [Nat.cast_one] using h1

/-- **Corollary 1.6 (ii).** Let `2 ≤ k < n` be integers and let `K ⊂ ℝⁿ` be compact. Consider the points `x ∈ K` for
which the `k`-dimensional linear subspaces `V` with `K ∩ (x + V) = {x}` form a set of Hausdorff dimension greater than
`k(n-k) - 1`. These points form a set of Hausdorff dimension at most `n - k + 1`. -/
theorem corollary_1_6_ii (n k : ℕ) (hk : 2 ≤ k) (hkn : k < n) {K : Set (E n)} (hK : IsCompact K) :
    dimH {x | x ∈ K ∧ ENNReal.ofReal ((k : ℝ) * ((n : ℝ) - k) - 1) <
      dimH {V : Gr n k | planeSection K V.1 x = {x}}} ≤ ((n - k + 1 : ℕ) : ℝ≥0∞) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
  have h1 := theorem_1_3 m k 1 (by omega) le_rfl (by omega) hK
  have h2 : ((m + k - k + 1 : ℕ) : ℝ≥0∞) = (m : ℝ≥0∞) + (1 : ℕ) := by
    rw [Nat.add_sub_cancel]; push_cast; rfl
  rw [h2]
  refine (dimH_mono ?_).trans h1
  rintro x ⟨hxK, hx⟩
  refine ⟨hxK, ?_⟩
  have h3 : (k : ℝ) * (((m + k : ℕ) : ℝ) - k) - 1 = (m : ℝ) * k - (1 : ℕ) := by push_cast; ring
  rw [h3] at hx
  refine hx.trans_le (dimH_mono fun V hV ↦ ?_)
  have hV' : planeSection K V.1 x = {x} := hV
  change μH[((1 : ℕ) : ℝ)] (planeSection K V.1 x) = 0
  rw [hV']
  have : NullSingletonClass (μH[((1 : ℕ) : ℝ)] : Measure (E (m + k))) :=
    Measure.noAtoms_hausdorff _ (by norm_num)
  exact measure_singleton x

end NullSec
