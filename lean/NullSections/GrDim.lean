-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Coord

/-!
# The dimension of the Grassmannian

A set of subspaces of full measure has Hausdorff dimension `mk`.
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace NullSec

variable {κ : Type*} [Fintype κ] {k m : ℕ}

/-- The point with given permuted coordinates. -/
private noncomputable def pt (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m))) (z : κ ⊕ Fin m → ℝ) :
    E (k + m) :=
  WithLp.toLp 2 fun p ↦ z (Sum.map e.symm id (finSumFinEquiv.symm (π.symm p)))

private theorem crd_pt (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m))) (z : κ ⊕ Fin m → ℝ) :
    crd e π 1 (pt e π z) = z := by
  funext i
  cases i <;> simp [crd, pt]

private theorem crd_sub (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m))) (x y : E (k + m)) :
    crd e π 1 (x - y) = crd e π 1 x - crd e π 1 y := by
  funext i
  cases i <;> simp [crd]

private theorem norm_crd_le (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m))) (x : E (k + m)) :
    ‖crd e π 1 x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
  cases i <;> simp only [crd, Sum.elim_inl, Sum.elim_inr, one_mul] <;> exact PiLp.norm_apply_le _ _

private theorem norm_pt_le (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m))) (z : κ ⊕ Fin m → ℝ)
    (hz : ‖z‖ ≤ 1) : ‖pt e π z‖ ≤ √((k + m : ℕ) : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have h : ∀ p ∈ Finset.univ, ‖pt e π z p‖ ^ 2 ≤ 1 := fun p _ ↦
    pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm z _).trans hz)
  simpa using Finset.sum_le_card_nsmul Finset.univ _ _ h

private theorem norm_PA_le (B : Fin m → κ → ℝ) (hB : B ∈ closedBall (0 : Fin m → κ → ℝ) 1)
    (z : κ ⊕ Fin m → ℝ) : ‖PA B z‖ ≤ (1 + dm κ) * ‖z‖ := by
  have hk : 0 ≤ dm κ := Nat.cast_nonneg _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a ↦ ?_
  have h4 : ∀ i, |B a i| ≤ 1 := fun i ↦ by
    rw [mem_closedBall_zero_iff] at hB
    exact ((norm_le_pi_norm (B a) i).trans (norm_le_pi_norm B a)).trans hB
  have h5 : |∑ i, B a i * z (Sum.inl i)| ≤ dm κ * ‖z‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h6 : ∀ i ∈ Finset.univ, |B a i * z (Sum.inl i)| ≤ ‖z‖ := fun i _ ↦ by
      rw [abs_mul]
      calc |B a i| * |z (Sum.inl i)| ≤ 1 * ‖z‖ :=
            mul_le_mul (h4 i) (norm_le_pi_norm z (Sum.inl i)) (abs_nonneg _) zero_le_one
        _ = ‖z‖ := one_mul _
    simpa [dm] using Finset.sum_le_card_nsmul Finset.univ _ _ h6
  have h7 : |z (Sum.inr a)| ≤ ‖z‖ := norm_le_pi_norm z (Sum.inr a)
  rw [Real.norm_eq_abs]
  calc |PA B z a| ≤ |z (Sum.inr a)| + |∑ i, B a i * z (Sum.inl i)| := abs_sub _ _
    _ ≤ _ := by linarith

/-- The chart does not shrink distances by more than a constant factor. -/
private theorem le_dist_planeOf (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m)))
    (A B : Fin m → κ → ℝ) (hA : A ∈ closedBall (0 : Fin m → κ → ℝ) 1)
    (hB : B ∈ closedBall (0 : Fin m → κ → ℝ) 1) :
    dist A B ≤ (1 + dm κ) * √((k + m : ℕ) : ℝ) * dist (planeOf e π A) (planeOf e π B) := by
  classical
  have hk : 0 ≤ dm κ := Nat.cast_nonneg _
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  set z : κ ⊕ Fin m → ℝ := Sum.elim (Pi.single i 1) (fun a ↦ A a i) with hz
  have hz1 : ‖z‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun q ↦ ?_
    rcases q with q | q
    · simp only [hz, Sum.elim_inl]
      by_cases hq : q = i
      · subst hq; simp
      · simp [Pi.single_eq_of_ne hq]
    · rw [mem_closedBall_zero_iff] at hA
      exact ((norm_le_pi_norm (A q) i).trans (norm_le_pi_norm A q)).trans hA
  set x : E (k + m) := pt e π z with hx
  have hsum : ∀ (C : Fin m → κ → ℝ) (b : Fin m), PA C z b = A b i - C b i := fun C b ↦ by
    simp [PA, hz, Pi.single_apply]
  have hxV : x ∈ (planeOf e π A).1 := by
    rw [mem_planeOf, hx, crd_pt]
    funext b
    rw [hsum, sub_self]; rfl
  set y : E (k + m) := (planeOf e π B).1.starProjection x with hy
  have hyW : PA B (crd e π 1 y) = 0 :=
    (mem_planeOf e π B y).1 (Submodule.starProjection_apply_mem _ _)
  have hxy : ‖x - y‖ ≤ dist (planeOf e π A) (planeOf e π B) * √((k + m : ℕ) : ℝ) := by
    have h1 : x - y = ((planeOf e π A).1.starProjection - (planeOf e π B).1.starProjection) x := by
      change x - y = (planeOf e π A).1.starProjection x - (planeOf e π B).1.starProjection x
      rw [Submodule.starProjection_eq_self_iff.2 hxV]
    rw [h1]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h2 : dist (planeOf e π A) (planeOf e π B) =
        ‖(planeOf e π A).1.starProjection - (planeOf e π B).1.starProjection‖ := by
      rw [← dist_eq_norm]; rfl
    rw [h2]
    exact mul_le_mul_of_nonneg_left (norm_pt_le e π z hz1) (norm_nonneg _)
  have h3 : PA B (crd e π 1 (x - y)) = PA B z := by
    rw [crd_sub, PA_sub, hyW, sub_zero, hx, crd_pt]
  have h4 := norm_PA_le B hB (crd e π 1 (x - y))
  rw [h3] at h4
  have h5 := (norm_le_pi_norm (PA B z) a).trans h4
  rw [hsum] at h5
  refine h5.trans ?_
  calc (1 + dm κ) * ‖crd e π 1 (x - y)‖ ≤ (1 + dm κ) *
        (dist (planeOf e π A) (planeOf e π B) * √((k + m : ℕ) : ℝ)) := by
        gcongr; exact (norm_crd_le e π _).trans hxy
    _ = _ := by ring

private theorem dimH_chart_le (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m)))
    (S : Set (Gr (k + m) k)) :
    dimH {A | A ∈ closedBall (0 : Fin m → κ → ℝ) 1 ∧ planeOf e π A ∈ S} ≤ dimH S := by
  let f : closedBall (0 : Fin m → κ → ℝ) 1 → Gr (k + m) k := fun A ↦ planeOf e π A.1
  have hf : AntilipschitzWith ⟨(1 + dm κ) * √((k + m : ℕ) : ℝ), by positivity⟩ f :=
    AntilipschitzWith.of_le_mul_dist fun A B ↦ le_dist_planeOf e π A.1 B.1 A.2 B.2
  have h1 : {A | A ∈ closedBall (0 : Fin m → κ → ℝ) 1 ∧ planeOf e π A ∈ S} =
      Subtype.val '' (f ⁻¹' S) := by
    ext A
    constructor
    · rintro ⟨hA, hS⟩
      exact ⟨⟨A, hA⟩, hS, rfl⟩
    · rintro ⟨B, hB, rfl⟩
      exact ⟨B.2, hB⟩
  rw [h1, isometry_subtype_coe.dimH_image]
  exact hf.dimH_preimage_le S

/-- A set of `k`-dimensional subspaces of full measure has the dimension `mk`. -/
theorem dimH_eq_of_ae (k m : ℕ) (S : Set (Gr (k + m) k))
    (h : ∀ᵐ V ∂grassmannian (k + m) k (Nat.le_add_right k m), V ∈ S) :
    dimH S = ((m * k : ℕ) : ℝ≥0∞) := by
  let e : Fin k ≃ Fin k := Equiv.refl _
  have hfin : Module.finrank ℝ (Fin m → Fin k → ℝ) = m * k := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul]
  refine le_antisymm ?_ ?_
  · refine dimH_le_of_planeOf e S _ fun π ↦ (dimH_mono (subset_univ _)).trans ?_
    rw [Real.dimH_univ_eq_finrank, hfin]
  · by_contra hlt
    have hlt' : dimH S < ((m * k : ℕ) : ℝ≥0∞) := not_le.1 hlt
    have hac : (volume : Measure (Fin m → Fin k → ℝ)) ≪ μH[((m * k : ℕ) : ℝ)] := by
      have h1 := Measure.absolutelyContinuous_isAddHaarMeasure
        (volume : Measure (Fin m → Fin k → ℝ))
        (μH[(Module.finrank ℝ (Fin m → Fin k → ℝ) : ℝ)] : Measure (Fin m → Fin k → ℝ))
      rwa [hfin] at h1
    have h2 := ae_of_planeOf e Sᶜ fun π ↦ by
      have h3 : volume {A | A ∈ closedBall (0 : Fin m → Fin k → ℝ) 1 ∧ planeOf e π A ∈ S} = 0 :=
        measure_zero_of_dimH_lt (d := ((m * k : ℕ) : ℝ≥0)) (by rw [NNReal.coe_natCast]; exact hac)
          ((dimH_chart_le e π S).trans_lt (by rw [ENNReal.coe_natCast]; exact hlt'))
      refine (ae_restrict_iff' isClosed_closedBall.measurableSet).2 ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with A hA hAb hS
      exact hA ⟨hAb, hS⟩
    have h4 : ∀ᵐ V ∂grassmannian (k + m) k (Nat.le_add_right k m), False := by
      filter_upwards [h, h2] with V hV hV'
      exact hV' hV
    have h5 := Filter.eventually_false_iff_eq_bot.1 h4
    exact (ae_neBot.2 (IsProbabilityMeasure.ne_zero _)).ne h5

end NullSec
