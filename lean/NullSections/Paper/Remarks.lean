-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Paper.Statements
public import NullSections.GrDim

/-!
# Two remarks of the introduction

The Grassmannian has dimension `mk`, and the bound of Theorem 1.3 is attained.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace NullSec

private theorem dimH_full (m k : ℕ) (S : Set (Gr (m + k) k))
    (h : ∀ᵐ V ∂grassmannian (m + k) k (Nat.le_add_left k m), V ∈ S) :
    dimH S = ((m * k : ℕ) : ℝ≥0∞) := by
  have key : ∀ (n : ℕ) (hn : n = k + m) (hkn : k ≤ n) (S : Set (Gr n k)),
      (∀ᵐ V ∂grassmannian n k hkn, V ∈ S) → dimH S = ((m * k : ℕ) : ℝ≥0∞) := by
    rintro n rfl hkn S h
    exact dimH_eq_of_ae k m S h
  exact key (m + k) (Nat.add_comm m k) _ S h

/-- The space of all `k`-dimensional subspaces of `ℝ^{m+k}` has Hausdorff dimension `mk`. -/
theorem dimH_grassmannian (m k : ℕ) :
    dimH (univ : Set (Gr (m + k) k)) = ((m * k : ℕ) : ℝ≥0∞) :=
  dimH_full m k univ (ae_of_all _ fun _ ↦ mem_univ _)

/-- The bound `m + j` of Theorem 1.3 cannot be lowered: for all `m ≥ 1` and `1 ≤ j < k` there is a compact set `K`
of dimension `m + j` such that for every `x ∈ K` the subspaces with a null section through `x` form a set of
dimension `mk`, which is greater than `mk - j`. -/
theorem sharp_theorem_1_3 (m k j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) :
    ∃ K : Set (E (m + k)), IsCompact K ∧ dimH K = m + j ∧
      ∀ x ∈ K, dimH {V : Gr (m + k) k | μH[j] (planeSection K V.1 x) = 0} =
        ((m * k : ℕ) : ℝ≥0∞) := by
  obtain ⟨K, hK, hd, hV⟩ := proposition_1_4 m k j hm hj hjk
  refine ⟨K, hK, hd, fun x hx ↦ dimH_full m k _ ?_⟩
  filter_upwards [hV] with V h
  exact h x hx

end NullSec
