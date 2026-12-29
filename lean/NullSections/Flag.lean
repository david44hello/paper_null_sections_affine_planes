-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Core

/-!
# The flag identity

A null section projects to a null set of translations in the intermediate space.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

/-- The vector `(h, X h)` of the graph of `X`. -/
def up (X : M → I → ℝ) (h : I → ℝ) : I ⊕ M → ℝ := Sum.elim h (fun a ↦ ∑ i, X a i * h i)

theorem PA_add_up (X : M → I → ℝ) (w : I ⊕ M → ℝ) (h : I → ℝ) : PA X (w + up X h) = PA X w := by
  funext a
  simp only [PA, up, Pi.add_apply, Sum.elim_inl, Sum.elim_inr, mul_add, Finset.sum_add_distrib]
  ring

/-- The linear map `z ↦ (T_D z)` in the coordinates of `ℝᴵ`. -/
private noncomputable def fstLin (D : I ⊕ M → L → ℝ) : ((I ⊕ L) ⊕ M → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun z i := TD D z (Sum.inl i)
  map_add' x y := by
    funext i
    simp only [TD, Sum.elim_inl, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    funext i
    simp only [TD, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ by ring

theorem flag_null {K : Set ((I ⊕ L) ⊕ M → ℝ)} {X : M → I → ℝ} {D : I ⊕ M → L → ℝ}
    {x : (I ⊕ L) ⊕ M → ℝ} (hx : x ∈ nullPts (dm I) K (glue X D)) :
    volume {h : I → ℝ | TD D x + up X h ∈ TD D '' K} = 0 := by
  obtain ⟨-, h0⟩ := hx
  let T := LinearMap.toContinuousLinearMap (fstLin (I := I) (L := L) (M := M) D)
  let f : ((I ⊕ L) ⊕ M → ℝ) → (I → ℝ) := fun z ↦ T z - T x
  have hf : LipschitzWith ‖T‖₊ f := by
    refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
    simpa [f, dist_eq_norm] using T.lipschitz.dist_le_mul y z
  have hsub : {h : I → ℝ | TD D x + up X h ∈ TD D '' K} ⊆
      f '' {z | z ∈ K ∧ PA (glue X D) z = PA (glue X D) x} := by
    rintro h ⟨z, hzK, hz⟩
    refine ⟨z, ⟨hzK, ?_⟩, ?_⟩
    · rw [← PA_TD, ← PA_TD, hz, PA_add_up]
    · funext i
      have h1 := congrFun hz (Sum.inl i)
      simp only [Pi.add_apply, up, Sum.elim_inl] at h1
      change TD D z (Sum.inl i) - TD D x (Sum.inl i) = h i
      rw [h1]; ring
  refine measure_mono_null hsub ?_
  rw [← hausdorffMeasure_pi_real]
  refine le_antisymm ((hf.hausdorffMeasure_image_le (Nat.cast_nonneg _) _).trans ?_) bot_le
  rw [h0, mul_zero]

end NullSec
