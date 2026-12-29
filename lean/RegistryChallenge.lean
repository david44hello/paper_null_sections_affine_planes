-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# Statements of the main theorems

Theorems 1.2, 1.3 and 1.5, Proposition 1.4 and Corollary 1.6 with all definitions that they use. The proofs
are left open in this file. They stand in the library `NullSections`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace NullSec

/-- Euclidean `n`-space. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The section `K ∩ (x + V)`. -/
def planeSection {n : ℕ} (K : Set (E n)) (V : Submodule ℝ (E n)) (x : E n) : Set (E n) :=
  K ∩ (fun v ↦ x + v) '' (V : Set (E n))

/-- The Grassmannian `G(n,k)`: all `k`-dimensional linear subspaces of `ℝⁿ`. -/
def Gr (n k : ℕ) : Type := {V : Submodule ℝ (E n) // Module.finrank ℝ V = k}

/-- The distance of two subspaces is the operator norm of the difference of the orthogonal projections
onto them. -/
noncomputable instance instMetricSpaceGr (n k : ℕ) : MetricSpace (Gr n k) :=
  MetricSpace.induced (fun V : Gr n k ↦ V.1.starProjection)
    (fun _ _ h ↦ Subtype.ext (Submodule.starProjection_inj.1 h)) inferInstance

/-- The Borel structure of `G(n,k)`, given by the orthogonal projections onto the subspaces. -/
instance instMeasurableSpaceGr (n k : ℕ) : MeasurableSpace (Gr n k) :=
  MeasurableSpace.comap (fun V : Gr n k ↦ V.1.starProjection) (borel (E n →L[ℝ] E n))

/-- The coordinate subspace spanned by the first `k` basis vectors. -/
def stdSubspace (n k : ℕ) (hk : k ≤ n) : Gr n k :=
  ⟨Submodule.span ℝ (range fun i : Fin k ↦ (EuclideanSpace.single (Fin.castLE hk i) (1 : ℝ) : E n)),
    (congrArg (fun f : Fin k → E n ↦ Module.finrank ℝ (Submodule.span ℝ (range f)))
      (funext fun i ↦ (EuclideanSpace.basisFun_apply (Fin n) ℝ (Fin.castLE hk i)).symm)).trans
      ((finrank_span_eq_card ((EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.linearIndependent.comp
        (Fin.castLE hk) (Fin.castLE_injective hk))).trans (Fintype.card_fin k))⟩

/-- The action of the orthogonal group on `G(n,k)`. An orthogonal matrix is injective, so the image has
the same dimension. -/
def rotate {n k : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ) (V : Gr n k) : Gr n k :=
  ⟨V.1.map (Matrix.toEuclideanLin (Q : Matrix (Fin n) (Fin n) ℝ)),
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ ((WithLp.toLp_injective 2).comp
      ((Matrix.mulVec_injective_of_isUnit (Unitary.isUnit_coe (U := Q))).comp
        (WithLp.ofLp_injective 2))) V.1)).symm.trans V.2⟩

/-- The orthogonal group is compact. -/
instance instCompactSpaceOrthogonal (n : ℕ) :
    CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
  (inferInstance : CompactSpace (unitary (Matrix (Fin n) (Fin n) ℝ)))

/-- The rotation-invariant probability measure on `G(n,k)`: the image of the Haar probability
measure of the orthogonal group under `Q ↦ Q V₀`, where `V₀` is the coordinate subspace. The library
proves in `NullSections/Grass/Grassmannian.lean` that it is a probability measure and that rotations
preserve it. -/
def grassmannian (n k : ℕ) (hk : k ≤ n) : Measure (Gr n k) :=
  (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts
    (Matrix.orthogonalGroup (Fin n) ℝ))).map fun Q ↦ rotate Q (stdSubspace n k hk)

/-- **Theorem 1.2.** Let `m ≥ 1` and `1 ≤ j < k` be integers with `j ≥ m` or `k ≤ 2j`, and let `K ⊂ ℝ^{m+k}` be
compact. For almost every `k`-dimensional linear subspace `V` of `ℝ^{m+k}`, the points `x ∈ K` for which the section
`K ∩ (x + V)` has zero `j`-dimensional Hausdorff measure form a set of Hausdorff dimension at most `m + j`. -/
theorem theorem_1_2 (m k j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) (h : m ≤ j ∨ k ≤ 2 * j)
    {K : Set (E (m + k))} (hK : IsCompact K) :
    ∀ᵐ V ∂grassmannian (m + k) k (Nat.le_add_left k m),
      dimH {x | x ∈ K ∧ μH[j] (planeSection K V.1 x) = 0} ≤ m + j := by sorry

/-- **Theorem 1.3.** Let `m ≥ 1` and `1 ≤ j < k` be integers, and let `K ⊂ ℝ^{m+k}` be compact. Consider the points
`x ∈ K` for which the `k`-dimensional linear subspaces `V` such that `K ∩ (x + V)` has zero `j`-dimensional Hausdorff
measure form a set of Hausdorff dimension greater than `mk - j`. These points form a set of Hausdorff dimension at most
`m + j`. -/
theorem theorem_1_3 (m k j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) {K : Set (E (m + k))}
    (hK : IsCompact K) :
    dimH {x | x ∈ K ∧ ENNReal.ofReal ((m : ℝ) * k - j) <
      dimH {V : Gr (m + k) k | μH[j] (planeSection K V.1 x) = 0}} ≤ m + j := by sorry

/-- **Proposition 1.4.** For all integers `m ≥ 1` and `1 ≤ j < k` there is a compact set `K ⊂ ℝ^{m+k}` of Hausdorff
dimension `m + j` such that, for almost every `k`-dimensional linear subspace `V`, the section `K ∩ (x + V)` has zero
`j`-dimensional Hausdorff measure for every `x ∈ K`. -/
theorem proposition_1_4 (m k j : ℕ) (_hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) :
    ∃ K : Set (E (m + k)), IsCompact K ∧ dimH K = m + j ∧
      ∀ᵐ V ∂grassmannian (m + k) k (Nat.le_add_left k m),
        ∀ x ∈ K, μH[j] (planeSection K V.1 x) = 0 := by sorry

/-- **Theorem 1.5.** Let `1 ≤ m ≤ j < k` be integers, let `K ⊂ ℝ^{m+k}` be compact, and let `0 < δ < 1`. Consider the
`k`-dimensional linear subspaces `V` for which the points `x ∈ K` such that `K ∩ (x + V)` has zero `j`-dimensional
Hausdorff measure form a set of Hausdorff dimension greater than `m + j + δ`. These subspaces form a set of Hausdorff
dimension at most `mk - (j - m) - γ`, where `γ = δ/(m+j)` if `m ≥ 2` and `γ = δ²/(m+j)` if `m = 1`. -/
theorem theorem_1_5 (m k j : ℕ) (hm : 1 ≤ m) (hmj : m ≤ j) (hjk : j < k) {K : Set (E (m + k))}
    (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    dimH {V : Gr (m + k) k | ENNReal.ofReal ((m : ℝ) + j + δ) <
        dimH {x | x ∈ K ∧ μH[j] (planeSection K V.1 x) = 0}} ≤
      ENNReal.ofReal ((m : ℝ) * k - ((j : ℝ) - m) -
        if m = 1 then δ ^ 2 / ((m : ℝ) + j) else δ / ((m : ℝ) + j)) := by sorry

/-- **Theorem 1.5, the consequence.** Let `1 ≤ m ≤ j < k` be integers and let `K ⊂ ℝ^{m+k}` be compact. Consider the
`k`-dimensional linear subspaces `V` for which the points `x ∈ K` such that `K ∩ (x + V)` has zero `j`-dimensional
Hausdorff measure form a set of Hausdorff dimension greater than `m + j`. These subspaces form a set of Hausdorff
dimension at most `mk - (j - m)`. -/
theorem theorem_1_5_consequence (m k j : ℕ) (hm : 1 ≤ m) (hmj : m ≤ j) (hjk : j < k)
    {K : Set (E (m + k))} (hK : IsCompact K) :
    dimH {V : Gr (m + k) k | (m : ℝ≥0∞) + j <
        dimH {x | x ∈ K ∧ μH[j] (planeSection K V.1 x) = 0}} ≤
      ENNReal.ofReal ((m : ℝ) * k - ((j : ℝ) - m)) := by sorry

/-- **Corollary 1.6 (i).** Let `2 ≤ k < n` be integers with `k = 2` or `k = n - 1`, and let `K ⊂ ℝⁿ` be compact. For
almost every `k`-dimensional linear subspace `V` of `ℝⁿ`, the points `x ∈ K` for which `K ∩ (x + V)` has zero length,
that is, zero one-dimensional Hausdorff measure, form a set of Hausdorff dimension at most `n - k + 1`. -/
theorem corollary_1_6_i (n k : ℕ) (hk : 2 ≤ k) (hkn : k < n) (h : k = 2 ∨ k = n - 1)
    {K : Set (E n)} (hK : IsCompact K) :
    ∀ᵐ V ∂grassmannian n k hkn.le,
      dimH {x | x ∈ K ∧ μH[1] (planeSection K V.1 x) = 0} ≤ ((n - k + 1 : ℕ) : ℝ≥0∞) := by sorry

/-- **Corollary 1.6 (ii).** Let `2 ≤ k < n` be integers and let `K ⊂ ℝⁿ` be compact. Consider the points `x ∈ K` for
which the `k`-dimensional linear subspaces `V` with `K ∩ (x + V) = {x}` form a set of Hausdorff dimension greater than
`k(n-k) - 1`. These points form a set of Hausdorff dimension at most `n - k + 1`. -/
theorem corollary_1_6_ii (n k : ℕ) (hk : 2 ≤ k) (hkn : k < n) {K : Set (E n)} (hK : IsCompact K) :
    dimH {x | x ∈ K ∧ ENNReal.ofReal ((k : ℝ) * ((n : ℝ) - k) - 1) <
      dimH {V : Gr n k | planeSection K V.1 x = {x}}} ≤ ((n - k + 1 : ℕ) : ℝ≥0∞) := by sorry

end NullSec
