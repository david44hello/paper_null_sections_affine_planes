-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.SliceTools

/-!
# The intermediate space has a density

A bounded averaged energy gives absolute continuity.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

theorem slice_ac (b B : ℝ) (ω : Measure (M → I ⊕ L → ℝ)) [IsFiniteMeasure ω]
    (hbox : ω (closedBall 0 b)ᶜ = 0)
    (hE : ∀ ε : ℝ, 0 < ε → ∫⁻ Q in closedBall (0 : I → L → ℝ) 1, (∫⁻ A, ∫⁻ A',
      ENNReal.ofReal (Real.exp (-Real.pi * msq (fstC A - fstC A') / 1 ^ 2)) *
        ENNReal.ofReal (ε ^ (-(dm M * dm L)) *
          Real.exp (-Real.pi * msq (shB A Q - shB A' Q) / ε ^ 2)) ∂ω ∂ω) ≤ ENNReal.ofReal B) :
    (ω.prod (volume.restrict (closedBall (0 : I → L → ℝ) 1))).map (fun p ↦ toD p.1 p.2) ≪
      volume := by
  set U : Measure (I → L → ℝ) := volume.restrict (closedBall (0 : I → L → ℝ) 1) with hU
  have hUf : IsFiniteMeasure U := ⟨by
    rw [hU, Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  let g : (I → L → ℝ) → (M → I ⊕ L → ℝ) → M × L → ℝ := fun Q A ↦ unc (shB A Q)
  have hg : Continuous fun p : (I → L → ℝ) × (M → I ⊕ L → ℝ) ↦ g p.1 p.2 :=
    continuous_unc.comp (continuous_shB.comp continuous_swap)
  have hgQ : ∀ Q, Measurable (g Q) := fun Q ↦ (hg.comp (Continuous.prodMk_right Q)).measurable
  let E : (I → L → ℝ) → (M × L → ℝ) → ℝ≥0∞ := fun Q ξ ↦ ‖ft (ω.map (g Q)) ξ‖ₑ ^ 2
  have hE1 : Measurable (Function.uncurry E) := by
    have h1 := continuous_ft_family (ι := M × L) ω (fun (_ : I → L → ℝ) _ ↦ (1 : ℝ))
      continuous_const (fun _ _ ↦ by simp) g hg
    have h2 : Function.uncurry E = fun p : (I → L → ℝ) × (M × L → ℝ) ↦
        ‖∫ A, (((1 : ℝ) : ℂ)) * Complex.exp
          (((-(2 * Real.pi * ∑ i, g p.1 A i * p.2 i) : ℝ) : ℂ) * Complex.I) ∂ω‖ₑ ^ 2 := by
      funext p
      simp only [Function.uncurry, E, Complex.ofReal_one, one_mul]
      rw [ft_map' ω (g p.1) (hgQ p.1)]
    rw [h2]
    exact h1.measurable.enorm.pow_const 2
  have hbox' : ∀ᵐ A ∂ω, A ∈ closedBall (0 : M → I ⊕ L → ℝ) b := by rw [ae_iff]; exact hbox
  set c : ℝ := Real.exp (Real.pi * (dm M * (dm I * (2 * b) ^ 2))) with hc
  have hlow : ∀ A ∈ closedBall (0 : M → I ⊕ L → ℝ) b, ∀ A' ∈ closedBall (0 : M → I ⊕ L → ℝ) b,
      1 ≤ ENNReal.ofReal c *
        ENNReal.ofReal (Real.exp (-Real.pi * msq (fstC A - fstC A') / 1 ^ 2)) := by
    intro A hA A' hA'
    rw [mem_closedBall_zero_iff] at hA hA'
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
    have h1 : msq (fstC A - fstC A') ≤ dm M * (dm I * (2 * b) ^ 2) := by
      have h2 : ∀ a i, (fstC A - fstC A') a i ^ 2 ≤ (2 * b) ^ 2 := fun a i ↦ by
        have h3 : |(fstC A - fstC A') a i| ≤ 2 * b := by
          have e1 := (norm_le_pi_norm (A a) (Sum.inl i)).trans (norm_le_pi_norm A a)
          have e2 := (norm_le_pi_norm (A' a) (Sum.inl i)).trans (norm_le_pi_norm A' a)
          rw [Real.norm_eq_abs] at e1 e2
          calc |A a (Sum.inl i) - A' a (Sum.inl i)| ≤ |A a (Sum.inl i)| + |A' a (Sum.inl i)| :=
                abs_sub _ _
            _ ≤ 2 * b := by linarith
        calc _ = |(fstC A - fstC A') a i| ^ 2 := (sq_abs _).symm
          _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h3 2
      have h4 : ∀ a ∈ Finset.univ, ∑ i, (fstC A - fstC A') a i ^ 2 ≤ dm I * (2 * b) ^ 2 :=
        fun a _ ↦ by simpa [dm] using Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ ↦ h2 a i
      simpa [dm, msq] using Finset.sum_le_card_nsmul Finset.univ _ _ h4
    rw [one_pow, div_one]
    nlinarith [Real.pi_pos]
  have hfin : ∫⁻ Q, (∫⁻ ξ, E Q ξ) ∂U ≤ ENNReal.ofReal c * ENNReal.ofReal B := by
    refine energy_sup U E hE1 _ fun ε hε ↦ ?_
    refine le_trans ?_ (mul_le_mul_right (hE ε hε) _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun Q ↦ ?_
    simp only [E]
    rw [energy_map ω (g Q) (hgQ Q) ε hε, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (hbox'.mono fun A hA ↦ ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (hbox'.mono fun A' hA' ↦ ?_)
    rw [← mul_assoc, dm_prod, show nsq (g Q A - g Q A') = msq (shB A Q - shB A' Q) from by
      rw [msq_eq_nsq, unc_sub]]
    exact le_mul_of_one_le_left' (hlow A hA A' hA')
  have hac : ∀ᵐ Q ∂U, ω.map (g Q) ≪ volume := by
    have h1 := ae_lt_top hE1.lintegral_prod_right'
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hfin)
    filter_upwards [h1] with Q hQ
    exact ac_of_ft _ hQ.ne
  have hTm : Measurable fun p : (M → I ⊕ L → ℝ) × (I → L → ℝ) ↦ toD p.1 p.2 :=
    continuous_toD.measurable
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 ↦ ?_
  -- almost every section of a null set is null
  have hsec : ∀ᵐ Q ∂(volume : Measure (I → L → ℝ)),
      volume {B : M → L → ℝ | (Sum.elim Q B : I ⊕ M → L → ℝ) ∈ N} = 0 := by
    have h1 := lintegral_rows (I := I) (M := M) (L := L) (N.indicator 1)
      (measurable_one.indicator hN)
    rw [lintegral_indicator_one hN, h0] at h1
    have h2 : Measurable fun Q : I → L → ℝ ↦
        ∫⁻ B : M → L → ℝ, N.indicator (1 : (I ⊕ M → L → ℝ) → ℝ≥0∞) (Sum.elim Q B) :=
      ((measurable_one.indicator hN).comp measurable_rows).lintegral_prod_right'
    have h3 := (lintegral_eq_zero_iff h2).1 h1.symm
    filter_upwards [h3] with Q hQ
    have h4 : MeasurableSet {B : M → L → ℝ | (Sum.elim Q B : I ⊕ M → L → ℝ) ∈ N} :=
      (measurable_rows.comp (measurable_prodMk_left (x := Q))) hN
    rw [← lintegral_indicator_one h4]
    exact hQ
  rw [Measure.map_apply hTm hN, Measure.prod_apply_symm (hTm hN),
    lintegral_eq_zero_iff (measurable_measure_prodMk_right (hTm hN))]
  filter_upwards [hac, ae_restrict_of_ae hsec] with Q h1 h2
  have h3 : volume (unc '' {B : M → L → ℝ | (Sum.elim Q B : I ⊕ M → L → ℝ) ∈ N}) = 0 := by
    have h4 : unc '' {B : M → L → ℝ | (Sum.elim Q B : I ⊕ M → L → ℝ) ∈ N} =
        (MeasurableEquiv.curry M L ℝ) ⁻¹' {B | (Sum.elim Q B : I ⊕ M → L → ℝ) ∈ N} := by
      ext ξ
      constructor
      · rintro ⟨B, hB, rfl⟩; exact hB
      · intro hξ; exact ⟨fun a l ↦ ξ (a, l), hξ, rfl⟩
    have h5 : MeasurableSet {B : M → L → ℝ | (Sum.elim Q B : I ⊕ M → L → ℝ) ∈ N} :=
      (measurable_rows.comp (measurable_prodMk_left (x := Q))) hN
    rw [h4, ← mp_unc.map_eq, Measure.map_apply continuous_unc.measurable
      ((MeasurableEquiv.curry M L ℝ).measurable h5)]
    exact h2
  have h6 := h1 h3
  refine measure_mono_null (fun A hA ↦ ?_)
    (nonpos_iff_eq_zero.1 ((Measure.le_map_apply (hgQ Q).aemeasurable _).trans h6.le))
  exact ⟨shB A Q, hA, rfl⟩

end NullSec
