-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.SliceDefs

/-!
# Disintegration over the intermediate space

Conditional measures of the first columns.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

private theorem norm_toD_le {b : ℝ} (hb : 0 < b) {A : M → I ⊕ L → ℝ} {Q : I → L → ℝ}
    (hA : A ∈ closedBall (0 : M → I ⊕ L → ℝ) b) (hQ : Q ∈ closedBall (0 : I → L → ℝ) 1) :
    toD A Q ∈ closedBall (0 : I ⊕ M → L → ℝ) (1 + b + dm I * b) := by
  rw [mem_closedBall_zero_iff] at hA hQ ⊢
  have hAe : ∀ a i, ‖A a i‖ ≤ b := fun a i ↦
    ((norm_le_pi_norm (A a) i).trans (norm_le_pi_norm A a)).trans hA
  have hQe : ∀ i l, ‖Q i l‖ ≤ 1 := fun i l ↦
    ((norm_le_pi_norm (Q i) l).trans (norm_le_pi_norm Q i)).trans hQ
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_
  cases c with
  | inl i =>
    simp only [toD, Sum.elim_inl]
    exact (hQe i l).trans (by linarith [show 0 ≤ dm I * b by positivity])
  | inr a =>
    simp only [toD, shB, Sum.elim_inr]
    have h1 : ‖∑ i, A a (Sum.inl i) * Q i l‖ ≤ dm I * b := by
      refine (norm_sum_le _ _).trans ?_
      have h2 : ∀ i ∈ Finset.univ, ‖A a (Sum.inl i) * Q i l‖ ≤ b := fun i _ ↦ by
        rw [norm_mul]
        calc _ ≤ b * 1 := mul_le_mul (hAe _ _) (hQe _ _) (norm_nonneg _) hb.le
          _ = b := mul_one b
      simpa [dm] using Finset.sum_le_card_nsmul Finset.univ _ _ h2
    calc _ ≤ ‖A a (Sum.inr l)‖ + ‖∑ i, A a (Sum.inl i) * Q i l‖ := norm_add_le _ _
      _ ≤ b + dm I * b := add_le_add (hAe _ _) h1
      _ ≤ _ := by linarith

private theorem norm_fstC_le (A : M → I ⊕ L → ℝ) : ‖fstC A‖ ≤ ‖A‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦
      (norm_le_pi_norm (A a) (Sum.inl i)).trans (norm_le_pi_norm A a)

/-- A kernel into a product whose first marginals have densities is given by a kernel of fibers. -/
private theorem disint_ac {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) [SigmaFinite μ] (Ω : Kernel S (X × Y)) [IsFiniteKernel Ω]
    (hac : ∀ s, (Ω s).map Prod.fst ≪ μ) (BX : Set X) (BY : Set Y) (hBX : MeasurableSet BX)
    (hBY : MeasurableSet BY) (h1 : ∀ s, Ω s (Prod.fst ⁻¹' BXᶜ) = 0)
    (h2 : ∀ s, Ω s (Prod.snd ⁻¹' BYᶜ) = 0) :
    ∃ F : Kernel (S × X) Y, IsSFiniteKernel F ∧ (∀ p, IsFiniteMeasure (F p)) ∧
      (∀ p, F p BYᶜ = 0) ∧ (∀ p, p.2 ∉ BX → F p = 0) ∧
      ∀ s, ∀ g : X × Y → ℝ≥0∞, Measurable g →
        ∫⁻ z, g z ∂(Ω s) = ∫⁻ x, ∫⁻ y, g (x, y) ∂(F (s, x)) ∂μ := by
  classical
  let κ₂ : Kernel (S × X) Y := Ω.condKernel
  have hdis : Ω.fst ⊗ₖ κ₂ = Ω := Kernel.disintegrate Ω Ω.condKernel
  -- a jointly measurable density of the first marginal
  obtain ⟨ν, hνp, hν1, hν2⟩ : ∃ ν : Measure X, IsFiniteMeasure ν ∧ μ ≪ ν ∧ ν ≪ μ := by
    obtain ⟨ν, hν, h3, h4⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
    exact ⟨ν, hν, h3, h4⟩
  let η : Kernel S X := Kernel.const S ν
  have hfst : ∀ s, Ω.fst s = (Ω s).map Prod.fst := fun s ↦ Kernel.fst_apply _ _
  have hacν : ∀ s, Ω.fst s ≪ η s := fun s ↦ by
    rw [hfst, Kernel.const_apply]; exact (hac s).trans hν1
  let r : S × X → ℝ≥0∞ := fun p ↦ Kernel.rnDeriv Ω.fst η p.1 p.2 * ν.rnDeriv μ p.2
  have hr : Measurable r := (Kernel.measurable_rnDeriv Ω.fst η).mul
    ((Measure.measurable_rnDeriv ν μ).comp measurable_snd)
  have hdens : ∀ s, Ω.fst s = μ.withDensity fun x ↦ r (s, x) := by
    intro s
    have e1 : Ω.fst s = ν.withDensity (Kernel.rnDeriv Ω.fst η s) := by
      have h3 := Kernel.withDensity_rnDeriv_eq (hacν s)
      rw [Kernel.withDensity_apply _ (Kernel.measurable_rnDeriv _ _), Kernel.const_apply] at h3
      exact h3.symm
    have e2 : ν = μ.withDensity (ν.rnDeriv μ) := (Measure.withDensity_rnDeriv_eq ν μ hν2).symm
    rw [e1]
    nth_rewrite 1 [e2]
    rw [← withDensity_mul _ (Measure.measurable_rnDeriv ν μ) (Kernel.measurable_rnDeriv_right _ _ s)]
    congr 1
    funext x
    exact mul_comm _ _
  -- the good parameters
  let T : Set (S × X) := {p | r p < ∞} ∩ {p | κ₂ p BYᶜ = 0} ∩ {p | p.2 ∈ BX}
  have hT : MeasurableSet T := ((measurableSet_lt hr measurable_const).inter
    ((κ₂.measurable_coe hBY.compl) (measurableSet_singleton 0))).inter (measurable_snd hBX)
  have hTae : ∀ s, ∀ᵐ x ∂(Ω.fst s), (s, x) ∈ T := by
    intro s
    have e1 : ∀ᵐ x ∂(Ω.fst s), r (s, x) < ∞ := by
      have h3 : ∫⁻ x, r (s, x) ∂μ ≠ ∞ := by
        have h4 : Ω.fst s univ = ∫⁻ x, r (s, x) ∂μ := by
          rw [hdens s, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        rw [← h4]; exact measure_ne_top _ _
      have h5 := ae_lt_top (hr.comp (measurable_prodMk_left (x := s))) h3
      exact ((hfst s) ▸ hac s).ae_le h5
    have e2 : ∀ᵐ x ∂(Ω.fst s), κ₂ (s, x) BYᶜ = 0 := by
      have h3 : ∫⁻ x, κ₂ (s, x) BYᶜ ∂(Ω.fst s) = 0 := by
        have h4 : (Ω.fst ⊗ₖ κ₂) s (Prod.snd ⁻¹' BYᶜ) = 0 := by rw [hdis]; exact h2 s
        rw [Kernel.compProd_apply (measurable_snd hBY.compl)] at h4
        exact h4
      have h5 := (lintegral_eq_zero_iff
        ((κ₂.measurable_coe hBY.compl).comp (measurable_prodMk_left (x := s)))).1 h3
      exact h5
    have e3 : ∀ᵐ x ∂(Ω.fst s), x ∈ BX := by
      rw [ae_iff, hfst]
      change (Measure.map Prod.fst (Ω s)) BXᶜ = 0
      rw [Measure.map_apply measurable_fst hBX.compl]
      exact h1 s
    filter_upwards [e1, e2, e3] with x h3 h4 h5
    exact ⟨⟨h3, h4⟩, h5⟩
  let r' : S × X → ℝ≥0∞ := T.indicator r
  have hr' : Measurable r' := hr.indicator hT
  have hr't : ∀ p, r' p ≠ ∞ := fun p ↦ by
    by_cases hp : p ∈ T
    · rw [show r' p = r p from indicator_of_mem hp _]; exact hp.1.1.ne
    · rw [show r' p = 0 from indicator_of_notMem hp _]; exact ENNReal.zero_ne_top
  have hunc : Measurable (Function.uncurry fun (p : S × X) (_ : Y) ↦ r' p) := hr'.comp measurable_fst
  let F : Kernel (S × X) Y := κ₂.withDensity fun p _ ↦ r' p
  have hF : ∀ p, F p = r' p • κ₂ p := fun p ↦ by
    rw [Kernel.withDensity_apply _ hunc, withDensity_const]
  refine ⟨F, Kernel.IsSFiniteKernel.withDensity _ fun p _ ↦ hr't p, fun p ↦ ?_, fun p ↦ ?_,
    fun p hp ↦ ?_, fun s g hg ↦ ?_⟩
  · rw [hF]; exact Measure.smul_finite _ (hr't p)
  · rw [hF, Measure.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ T
    · rw [show κ₂ p BYᶜ = 0 from hp.1.2, mul_zero]
    · rw [show r' p = 0 from indicator_of_notMem hp _, zero_mul]
  · rw [hF, show r' p = 0 from indicator_of_notMem (show p ∉ T from fun h ↦ hp h.2) _, zero_smul]
  · have e1 : ∫⁻ z, g z ∂(Ω s) = ∫⁻ x, ∫⁻ y, g (x, y) ∂(κ₂ (s, x)) ∂(Ω.fst s) := by
      nth_rewrite 1 [← hdis]
      exact Kernel.lintegral_compProd _ _ _ hg
    have hm : Measurable fun x ↦ ∫⁻ y, g (x, y) ∂(κ₂ (s, x)) := by
      have h3 : Measurable fun q : (S × X) × Y ↦ g (q.1.2, q.2) :=
        hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      exact (Measurable.lintegral_kernel_prod_right' h3).comp (measurable_prodMk_left (x := s))
    have hrs : Measurable fun x ↦ r (s, x) := hr.comp measurable_prodMk_left
    have e2 : ∀ᵐ x ∂μ, r (s, x) * ∫⁻ y, g (x, y) ∂(κ₂ (s, x)) =
        r' (s, x) * ∫⁻ y, g (x, y) ∂(κ₂ (s, x)) := by
      have h3 := hTae s
      rw [hdens s, ae_withDensity_iff hrs] at h3
      filter_upwards [h3] with x hx
      by_cases hp : (s, x) ∈ T
      · rw [show r' (s, x) = r (s, x) from indicator_of_mem hp _]
      · rw [show r (s, x) = 0 from by_contra fun h ↦ hp (hx h),
          show r' (s, x) = 0 from indicator_of_notMem hp _]
    rw [e1, hdens s, lintegral_withDensity_eq_lintegral_mul _ hrs hm]
    refine lintegral_congr_ae (e2.mono fun x hx ↦ ?_)
    simp only [Pi.mul_apply]
    rw [hx, hF, lintegral_smul_measure, smul_eq_mul]

theorem slice_disint {S : Type*} [MeasurableSpace S] (b : ℝ) (hb : 0 < b)
    (ω : Kernel S (M → I ⊕ L → ℝ)) [IsFiniteKernel ω] (hbox : ∀ s, ω s (closedBall 0 b)ᶜ = 0)
    (hac : ∀ s, ((ω s).prod (volume.restrict (closedBall (0 : I → L → ℝ) 1))).map
      (fun p ↦ toD p.1 p.2) ≪ volume) :
    ∃ (ωD : Kernel (S × (I ⊕ M → L → ℝ)) (M → I → ℝ)) (b' : ℝ), IsSFiniteKernel ωD ∧
      (∀ p, IsFiniteMeasure (ωD p)) ∧
      (∀ p, ωD p (closedBall 0 b)ᶜ = 0) ∧ (∀ p, p.2 ∉ closedBall 0 b' → ωD p = 0) ∧
      ∀ s, ∀ f : (M → I ⊕ L → ℝ) × (I → L → ℝ) → ℝ≥0∞, Measurable f →
        ∫⁻ A, (∫⁻ Q in closedBall 0 1, f (A, Q)) ∂(ω s) =
          ∫⁻ D, ∫⁻ X, f (glue X D, fun i ↦ D (Sum.inl i)) ∂(ωD (s, D)) := by
  set U : Measure (I → L → ℝ) := volume.restrict (closedBall (0 : I → L → ℝ) 1) with hU
  have hUf : IsFiniteMeasure U := ⟨by
    rw [hU, Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  let Tm : (M → I ⊕ L → ℝ) × (I → L → ℝ) → (I ⊕ M → L → ℝ) × (M → I → ℝ) :=
    fun p ↦ (toD p.1 p.2, fstC p.1)
  have hTm : Measurable Tm :=
    continuous_toD.measurable.prodMk (continuous_fstC.measurable.comp measurable_fst)
  let Ω₀ : Kernel S ((M → I ⊕ L → ℝ) × (I → L → ℝ)) := ω ×ₖ Kernel.const S U
  have hΩ₀ : ∀ s, Ω₀ s = (ω s).prod U := fun s ↦ by
    rw [Kernel.prod_apply, Kernel.const_apply]
  let Ω : Kernel S ((I ⊕ M → L → ℝ) × (M → I → ℝ)) := Ω₀.map Tm
  have hΩ : ∀ s, Ω s = ((ω s).prod U).map Tm := fun s ↦ by
    rw [Kernel.map_apply _ hTm, hΩ₀]
  have hfinΩ : IsFiniteKernel Ω := Kernel.IsFiniteKernel.map _ _
  have hgood : ∀ s, ∀ᵐ p ∂((ω s).prod U), p.1 ∈ closedBall (0 : M → I ⊕ L → ℝ) b ∧
      p.2 ∈ closedBall (0 : I → L → ℝ) 1 := by
    intro s
    have e1 : ∀ᵐ A ∂(ω s), A ∈ closedBall (0 : M → I ⊕ L → ℝ) b := by rw [ae_iff]; exact hbox s
    have e2 : ∀ᵐ Q ∂U, Q ∈ closedBall (0 : I → L → ℝ) 1 := ae_restrict_mem measurableSet_closedBall
    exact (Measure.quasiMeasurePreserving_fst.ae e1).and (Measure.quasiMeasurePreserving_snd.ae e2)
  obtain ⟨F, hF1, hF2, hF3, hF4, hF5⟩ := disint_ac (volume : Measure (I ⊕ M → L → ℝ)) Ω
    (fun s ↦ by
      rw [hΩ, Measure.map_map measurable_fst hTm]
      exact hac s)
    (closedBall 0 (1 + b + dm I * b)) (closedBall 0 b) measurableSet_closedBall
    measurableSet_closedBall
    (fun s ↦ by
      rw [hΩ, Measure.map_apply hTm (measurable_fst measurableSet_closedBall.compl)]
      refine measure_mono_null (fun p hp ↦ ?_) (ae_iff.1 (hgood s))
      exact fun h ↦ hp (norm_toD_le hb h.1 h.2))
    (fun s ↦ by
      rw [hΩ, Measure.map_apply hTm (measurable_snd measurableSet_closedBall.compl)]
      refine measure_mono_null (fun p hp ↦ ?_) (ae_iff.1 (hgood s))
      refine fun h ↦ hp ?_
      have h1 := h.1
      rw [mem_closedBall_zero_iff] at h1 ⊢
      exact (norm_fstC_le p.1).trans h1)
  refine ⟨F, 1 + b + dm I * b, hF1, hF2, hF3, hF4, fun s f hf ↦ ?_⟩
  let g : (I ⊕ M → L → ℝ) × (M → I → ℝ) → ℝ≥0∞ :=
    fun q ↦ f (glue q.2 q.1, fun i ↦ q.1 (Sum.inl i))
  have hg : Measurable g := by
    have h1 : Continuous fun q : (I ⊕ M → L → ℝ) × (M → I → ℝ) ↦ glue q.2 q.1 :=
      continuous_glue₂.comp continuous_swap
    have h2 : Continuous fun q : (I ⊕ M → L → ℝ) × (M → I → ℝ) ↦ fun i ↦ q.1 (Sum.inl i) := by
      fun_prop
    exact hf.comp (h1.measurable.prodMk h2.measurable)
  have h1 := hF5 s g hg
  rw [hΩ, lintegral_map hg hTm] at h1
  have h2 : ∀ p : (M → I ⊕ L → ℝ) × (I → L → ℝ), g (Tm p) = f p := fun p ↦ by
    simp only [g, Tm, glue_toD]
    rfl
  simp only [h2] at h1
  rw [lintegral_prod _ hf.aemeasurable] at h1
  exact h1

end NullSec
