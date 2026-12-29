-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Slice

/-!
# Slices with a uniform ball bound

The slices of a measure on matrices, restricted to the matrices with a uniform ball bound.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

private theorem ae_ae_zero {S Y Z : Type*} [MeasurableSpace S] [MeasurableSpace Y]
    [MeasurableSpace Z] (P : Measure S) (ν : Measure Y) [SFinite ν] (κ' : Kernel (S × Y) Z)
    [IsSFiniteKernel κ'] (f : (S × Y) × Z → ℝ≥0∞) (hf : Measurable f)
    (h : ∫⁻ s, (∫⁻ y, ∫⁻ z, f ((s, y), z) ∂(κ' (s, y)) ∂ν) ∂P = 0) :
    ∀ᵐ s ∂P, ∀ᵐ y ∂ν, ∀ᵐ z ∂(κ' (s, y)), f ((s, y), z) = 0 := by
  have h1 : Measurable fun q : S × Y ↦ ∫⁻ z, f (q, z) ∂(κ' q) :=
    Measurable.lintegral_kernel_prod_right' hf
  have h2 : Measurable fun s ↦ ∫⁻ y, ∫⁻ z, f ((s, y), z) ∂(κ' (s, y)) ∂ν :=
    Measurable.lintegral_prod_right' h1
  filter_upwards [(lintegral_eq_zero_iff h2).1 h] with s hs
  filter_upwards [(lintegral_eq_zero_iff (h1.comp measurable_prodMk_left)).1 hs] with y hy
  exact (lintegral_eq_zero_iff (hf.comp measurable_prodMk_left)).1 hy

theorem slice_good {S : Type*} [MeasurableSpace S] (b C θ' θ : ℝ) (hb : 0 < b) (hC : 0 ≤ C)
    (h0 : 0 ≤ θ') (h1 : θ' < θ) (h2 : θ < dm I) (P : Measure S) [IsFiniteMeasure P]
    (ω : Kernel S (M → I ⊕ L → ℝ)) (hbox : ∀ s, ω s (closedBall 0 b)ᶜ = 0)
    (hgr : ∀ s, Growth (ω s) (dm M * dm (I ⊕ L) - θ') C) :
    ∃ (ωN : ℕ → Kernel (S × (I ⊕ M → L → ℝ)) (M → I → ℝ)) (b' : ℝ),
      (∀ N, IsFiniteKernel (ωN N)) ∧ (∀ N p, ωN N p (closedBall 0 b)ᶜ = 0) ∧
      (∀ N p, Growth (ωN N p) (dm M * dm I - θ) N) ∧
      (∀ N p, p.2 ∉ closedBall 0 b' → ωN N p = 0) ∧
      (∀ N (f : S × (M → I ⊕ L → ℝ) × (I → L → ℝ) → ℝ≥0∞), Measurable f →
        ∫⁻ s, (∫⁻ D, ∫⁻ X, f (s, glue X D, fun i ↦ D (Sum.inl i)) ∂(ωN N (s, D))) ∂P ≤
          ∫⁻ s, ∫⁻ A, (∫⁻ Q in closedBall 0 1, f (s, A, Q)) ∂(ω s) ∂P) ∧
      (∀ E : Set (S × (M → I ⊕ L → ℝ)), MeasurableSet E → (∀ᵐ s ∂P, ∀ᵐ A ∂(ω s), (s, A) ∉ E) →
        ∀ N, ∀ᵐ s ∂P, ∀ᵐ D, ∀ᵐ X ∂(ωN N (s, D)), (s, glue X D) ∉ E) ∧
      (∀ g : S × (M → I ⊕ L → ℝ) → ℝ≥0∞, Measurable g →
        (∀ N, ∀ᵐ s ∂P, ∀ᵐ D, ∀ᵐ X ∂(ωN N (s, D)), g (s, glue X D) = 0) →
          ∀ᵐ s ∂P, ∀ᵐ A ∂(ω s), g (s, A) = 0) := by
  obtain ⟨ωD, G, b', hsf, hGm, hGmono, hωb, hωb', hid, hGae, hball⟩ :=
    slice (L := L) b C θ' θ hb hC h0 h1 h2 P ω hbox hgr
  have hfin : IsFiniteKernel ω := by
    obtain ⟨C₀, hC₀, hmass⟩ := mass_le_mat (M := M) (κ := I ⊕ L) b C (dm M * dm (I ⊕ L) - θ')
    exact ⟨⟨ENNReal.ofReal C₀, ENNReal.ofReal_lt_top, fun s ↦ hmass _ (hbox s) (hgr s)⟩⟩
  let w : ℕ → S × (I ⊕ M → L → ℝ) → (M → I → ℝ) → ℝ≥0∞ := fun N p X ↦
    (G N).indicator (fun _ ↦ 1) (p, X)
  have hw : ∀ N, Measurable (Function.uncurry (w N)) := fun N ↦
    measurable_const.indicator (hGm N)
  let ωN : ℕ → Kernel (S × (I ⊕ M → L → ℝ)) (M → I → ℝ) := fun N ↦ ωD.withDensity (w N)
  have hsec : ∀ N p, MeasurableSet {X | (p, X) ∈ G N} := fun N p ↦
    measurable_prodMk_left (hGm N)
  have hr : ∀ N p, ωN N p = (ωD p).restrict {X | (p, X) ∈ G N} := by
    intro N p
    simp only [ωN]
    rw [Kernel.withDensity_apply _ (hw N)]
    have h3 : w N p = ({X | (p, X) ∈ G N} : Set (M → I → ℝ)).indicator 1 := rfl
    rw [h3, withDensity_indicator_one (hsec N p)]
  have hrb : ∀ N p, ωN N p (closedBall 0 b)ᶜ = 0 := fun N p ↦ by
    rw [hr]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (hωb p).le) bot_le
  have hrg : ∀ N p, Growth (ωN N p) (dm M * dm I - θ) N := fun N p X u hu hu1 ↦ by
    rw [hr, Measure.restrict_apply isClosed_closedBall.measurableSet, inter_comm]
    exact hball N p X u hu hu1
  have hrf : ∀ N, IsFiniteKernel (ωN N) := fun N ↦ by
    obtain ⟨C₀, hC₀, hmass⟩ := mass_le_mat (M := M) (κ := I) b (N : ℝ) (dm M * dm I - θ)
    exact ⟨⟨ENNReal.ofReal C₀, ENNReal.ofReal_lt_top, fun p ↦ hmass _ (hrb N p) (hrg N p)⟩⟩
  have hup : ∀ N (f : S × (M → I ⊕ L → ℝ) × (I → L → ℝ) → ℝ≥0∞), Measurable f →
      ∫⁻ s, (∫⁻ D, ∫⁻ X, f (s, glue X D, fun i ↦ D (Sum.inl i)) ∂(ωN N (s, D))) ∂P ≤
        ∫⁻ s, ∫⁻ A, (∫⁻ Q in closedBall 0 1, f (s, A, Q)) ∂(ω s) ∂P := by
    intro N f hf
    rw [hid f hf]
    refine lintegral_mono fun s ↦ lintegral_mono fun D ↦ ?_
    rw [hr]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have hgl : Measurable fun q : (S × (I ⊕ M → L → ℝ)) × (M → I → ℝ) ↦ (q.1.1, glue q.2 q.1.2) :=
    (measurable_fst.comp measurable_fst).prodMk (continuous_glue₂.measurable.comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  refine ⟨ωN, b', hrf, hrb, hrg, fun N p hp ↦ ?_, hup, fun E hE hE0 N ↦ ?_, fun g hg hN ↦ ?_⟩
  · rw [hr, hωb' p hp, Measure.restrict_zero]
  · let f : S × (M → I ⊕ L → ℝ) × (I → L → ℝ) → ℝ≥0∞ := fun q ↦
      E.indicator (fun _ ↦ 1) (q.1, q.2.1)
    have hf : Measurable f := (measurable_const.indicator hE).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have h3 : ∫⁻ s, ∫⁻ A, (∫⁻ Q in closedBall 0 1, f (s, A, Q)) ∂(ω s) ∂P = 0 := by
      rw [← lintegral_zero (μ := P)]
      refine lintegral_congr_ae ?_
      filter_upwards [hE0] with s hs
      rw [← lintegral_zero (μ := ω s)]
      refine lintegral_congr_ae ?_
      filter_upwards [hs] with A hA
      have h4 : ∀ Q, f (s, A, Q) = 0 := fun Q ↦ indicator_of_notMem hA _
      simp only [h4, lintegral_zero]
    have h5 := le_antisymm ((hup N f hf).trans h3.le) bot_le
    have h6 := ae_ae_zero P volume (ωN N) (fun q ↦ E.indicator (fun _ ↦ 1) (q.1.1, glue q.2 q.1.2))
      ((measurable_const.indicator hE).comp hgl) h5
    filter_upwards [h6] with s hs
    filter_upwards [hs] with D hD
    filter_upwards [hD] with X hX hmem
    rw [indicator_of_mem hmem] at hX
    exact one_ne_zero hX
  · have h3 : ∀ᵐ s ∂P, ∀ᵐ D, ∫⁻ X, g (s, glue X D) ∂(ωD (s, D)) = 0 := by
      filter_upwards [hGae, ae_all_iff.2 hN] with s hs1 hs2
      filter_upwards [hs1, ae_all_iff.2 hs2] with D hD1 hD2
      have h4 : ∀ᵐ X ∂(ωD (s, D)), ¬ ∀ N, ((s, D), X) ∉ G N := measure_eq_zero_iff_ae_notMem.1 hD1
      have h5 : ∀ᵐ X ∂(ωD (s, D)), ∀ N, ((s, D), X) ∈ G N → g (s, glue X D) = 0 := by
        refine ae_all_iff.2 fun N ↦ ?_
        have h6 := hD2 N
        rw [hr] at h6
        exact (ae_restrict_iff' (hsec N (s, D))).1 h6
      rw [← lintegral_zero (μ := ωD (s, D))]
      refine lintegral_congr_ae ?_
      filter_upwards [h4, h5] with X hX1 hX2
      push Not at hX1
      obtain ⟨N, hX⟩ := hX1
      exact hX2 N hX
    have h7 : ∫⁻ s, ∫⁻ A, (∫⁻ _ in closedBall (0 : I → L → ℝ) 1, g (s, A)) ∂(ω s) ∂P = 0 := by
      rw [hid (fun q ↦ g (q.1, q.2.1)) (hg.comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))), ← lintegral_zero (μ := P)]
      refine lintegral_congr_ae ?_
      filter_upwards [h3] with s hs
      rw [← lintegral_zero (μ := (volume : Measure (I ⊕ M → L → ℝ)))]
      exact lintegral_congr_ae hs
    have hV : volume (closedBall (0 : I → L → ℝ) 1) ≠ 0 :=
      (measure_closedBall_pos _ _ one_pos).ne'
    simp only [setLIntegral_const] at h7
    have hgV : Measurable fun q : S × (M → I ⊕ L → ℝ) ↦
        g q * volume (closedBall (0 : I → L → ℝ) 1) := hg.mul_const _
    have h8 : Measurable fun s ↦ ∫⁻ A, g (s, A) * volume (closedBall (0 : I → L → ℝ) 1) ∂(ω s) :=
      Measurable.lintegral_kernel_prod_right' hgV
    filter_upwards [(lintegral_eq_zero_iff h8).1 h7] with s hs
    filter_upwards [(lintegral_eq_zero_iff (hgV.comp measurable_prodMk_left)).1 hs] with A hA
    exact (mul_eq_zero.1 hA).resolve_right hV

/-- The same for one measure. -/
theorem slice_one (b C θ' θ : ℝ) (hb : 0 < b) (hC : 0 ≤ C)
    (h0 : 0 ≤ θ') (h1 : θ' < θ) (h2 : θ < dm I) (ω : Measure (M → I ⊕ L → ℝ))
    (hbox : ω (closedBall 0 b)ᶜ = 0) (hgr : Growth ω (dm M * dm (I ⊕ L) - θ') C) :
    ∃ (ωN : ℕ → Kernel (I ⊕ M → L → ℝ) (M → I → ℝ)) (b' : ℝ),
      (∀ N, IsFiniteKernel (ωN N)) ∧ (∀ N D, ωN N D (closedBall 0 b)ᶜ = 0) ∧
      (∀ N D, Growth (ωN N D) (dm M * dm I - θ) N) ∧
      (∀ N D, D ∉ closedBall 0 b' → ωN N D = 0) ∧
      (∀ N (f : (M → I ⊕ L → ℝ) × (I → L → ℝ) → ℝ≥0∞), Measurable f →
        ∫⁻ D, (∫⁻ X, f (glue X D, fun i ↦ D (Sum.inl i)) ∂(ωN N D)) ≤
          ∫⁻ A, (∫⁻ Q in closedBall 0 1, f (A, Q)) ∂ω) ∧
      (∀ p : (M → I ⊕ L → ℝ) → Prop, (∀ᵐ A ∂ω, p A) →
        ∀ N, ∀ᵐ D, ∀ᵐ X ∂(ωN N D), p (glue X D)) ∧
      (∀ g : (M → I ⊕ L → ℝ) → ℝ≥0∞, Measurable g →
        (∀ N, ∀ᵐ D, ∀ᵐ X ∂(ωN N D), g (glue X D) = 0) → ∀ᵐ A ∂ω, g A = 0) := by
  obtain ⟨ωN, b', h3, h4, h5, h6, h7, h8, h9⟩ := slice_good (L := L) b C θ' θ hb hC h0 h1 h2
    (Measure.dirac ()) (Kernel.const Unit ω) (fun _ ↦ hbox) (fun _ ↦ hgr)
  refine ⟨fun N ↦ (ωN N).comap (fun D ↦ ((), D)) measurable_prodMk_left, b', fun N ↦ inferInstance,
    fun N D ↦ h4 N ((), D), fun N D ↦ h5 N ((), D), fun N D hD ↦ h6 N ((), D) hD, fun N f hf ↦ ?_,
    fun p hp N ↦ ?_, fun g hg hN ↦ ?_⟩
  · have h := h7 N (fun q ↦ f q.2) (hf.comp measurable_snd)
    rwa [lintegral_dirac, lintegral_dirac] at h
  · have hE := h8 (Prod.snd ⁻¹' toMeasurable ω {A | ¬ p A})
      (measurable_snd (measurableSet_toMeasurable _ _)) (ae_of_all _ fun s ↦ ?_) N
    · rw [ae_dirac_eq] at hE
      have hE' : ∀ᵐ D, ∀ᵐ X ∂(ωN N ((), D)), glue X D ∉ toMeasurable ω {A | ¬ p A} := hE
      filter_upwards [hE'] with D hD
      filter_upwards [hD] with X hX
      by_contra hc
      exact hX (subset_toMeasurable _ _ hc)
    · refine measure_eq_zero_iff_ae_notMem.1 ?_
      rw [Kernel.const_apply, measure_toMeasurable]
      exact hp
  · have h := h9 (fun q ↦ g q.2) (hg.comp measurable_snd) fun N ↦ by
      rw [ae_dirac_eq]; exact hN N
    rw [ae_dirac_eq] at h
    exact h

end NullSec
