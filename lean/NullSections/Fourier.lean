-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Gauss
public import NullSections.Tools

/-!
# The Fourier transform of functions

Plancherel's theorem and smooth cutoffs for functions on `ℝⁿ` with the supremum norm, from Mathlib's theorems on
Euclidean space.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory FourierTransform
open scoped ENNReal NNReal Topology ContDiff

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

/-- The square of an `L²` norm. -/
theorem eLpNorm_two_sq {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ)
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2) two_ne_zero hf
  have h2 : ((2 : ℝ≥0) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  simp only [h2, ENNReal.rpow_natCast] at h
  exact_mod_cast h

private theorem ofLp_embedding : MeasurableEmbedding (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) :=
  (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurableEmbedding

private theorem inner_eq (v w : EuclideanSpace ℝ ι) :
    inner ℝ v w = ∑ i, WithLp.ofLp w i * WithLp.ofLp v i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- The inverse Fourier integral is Mathlib's. -/
theorem fi_eq (u : (ι → ℝ) → ℂ) (y : ι → ℝ) :
    ∫ ξ, u ξ * Complex.exp (((2 * Real.pi * ∑ j, y j * ξ j : ℝ) : ℂ) * Complex.I) =
      𝓕⁻ (fun v : EuclideanSpace ℝ ι ↦ u (WithLp.ofLp v)) (WithLp.toLp 2 y) := by
  rw [Real.fourierInv_eq', ← (PiLp.volume_preserving_ofLp ι).integral_comp ofLp_embedding]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  simp only [inner_eq, smul_eq_mul]
  rw [mul_comm]

/-- The Fourier integral is Mathlib's. -/
theorem ff_eq (u : (ι → ℝ) → ℂ) (y : ι → ℝ) :
    ∫ ξ, u ξ * Complex.exp (((-(2 * Real.pi * ∑ j, ξ j * y j) : ℝ) : ℂ) * Complex.I) =
      𝓕 (fun v : EuclideanSpace ℝ ι ↦ u (WithLp.ofLp v)) (WithLp.toLp 2 y) := by
  rw [Real.fourier_eq', ← (PiLp.volume_preserving_ofLp ι).integral_comp ofLp_embedding]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  simp only [inner_eq, smul_eq_mul, neg_mul]
  rw [mul_comm]
  simp only [mul_comm]

private theorem continuous_inv (f : EuclideanSpace ℝ ι → ℂ) (h1 : Integrable f) :
    Continuous (𝓕⁻ f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by simpa using (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ ι)).neg) h1

/-- The integral transform of a function in `L¹ ∩ L²` is its transform in `L²`. -/
private theorem plancherel_euclid (f : EuclideanSpace ℝ ι → ℂ) (h1 : Integrable f)
    (h2 : MemLp f 2) : ∫⁻ w, ‖𝓕⁻ f w‖ₑ ^ 2 = ∫⁻ v, ‖f v‖ₑ ^ 2 := by
  set G : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) := h2.toLp f with hG
  set F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) := 𝓕⁻ G with hF
  have hFG : 𝓕 F = G := fourier_fourierInv_eq G
  have key : ∀ g : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ x, g x • F x = ∫ x, g x • 𝓕⁻ f x := by
    intro g hg hgc
    have hc : HasCompactSupport fun x ↦ (g x : ℂ) := hgc.comp_left (g := Complex.ofReal) rfl
    have hs : ContDiff ℝ ∞ fun x ↦ (g x : ℂ) := Complex.ofRealCLM.contDiff.comp hg
    set φ : SchwartzMap (EuclideanSpace ℝ ι) ℂ := hc.toSchwartzMap hs with hφ
    have hφx : ∀ x, φ x = (g x : ℂ) := fun _ ↦ rfl
    have e1 : inner ℂ (φ.toLp 2 volume) F = inner ℂ ((𝓕 φ).toLp 2 volume) G := by
      rw [← Lp.inner_fourier_eq, hFG, SchwartzMap.toLp_fourier_eq]
    have e2 : inner ℂ (φ.toLp 2 volume) F = ∫ x, g x • F x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [φ.coeFn_toLp two_ne_zero volume] with x hx
      rw [hx, hφx]
      simp [mul_comm]
    have e3 : inner ℂ ((𝓕 φ).toLp 2 volume) G =
        ∫ x, inner ℂ (𝓕 (φ : EuclideanSpace ℝ ι → ℂ) x) (f x) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(𝓕 φ).coeFn_toLp two_ne_zero volume, h2.coeFn_toLp] with x hx hx2
      rw [hx, hx2]
      rfl
    have e4 : ∫ x, inner ℂ (𝓕 (φ : EuclideanSpace ℝ ι → ℂ) x) (f x) =
        ∫ x, inner ℂ (φ x) (𝓕⁻ f x) := by
      have h := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
        (μ := (volume : Measure (EuclideanSpace ℝ ι)))
        (ν := (volume : Measure (EuclideanSpace ℝ ι)))
        (L := innerₗ (EuclideanSpace ℝ ι)) (innerSL ℂ : ℂ →L⋆[ℂ] ℂ →L[ℂ] ℂ)
        Real.continuous_fourierChar continuous_inner φ.integrable h1
      rw [flip_innerₗ] at h
      exact h
    rw [← e2, e1, e3, e4]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [hφx]
    simp [mul_comm]
  have hae : ∀ᵐ x, F x = 𝓕⁻ f x := ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp F).locallyIntegrable one_le_two)
    (continuous_inv f h1).locallyIntegrable key
  have hn : ‖F‖ₑ = ‖G‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← hFG, Lp.norm_fourier_eq]
  calc ∫⁻ w, ‖𝓕⁻ f w‖ₑ ^ 2 = ∫⁻ w, ‖F w‖ₑ ^ 2 :=
        lintegral_congr_ae (hae.mono fun x hx ↦ by simp only [hx])
    _ = ‖F‖ₑ ^ 2 := by rw [← eLpNorm_two_sq _ _ (Lp.aestronglyMeasurable F), Lp.enorm_def]
    _ = ‖G‖ₑ ^ 2 := by rw [hn]
    _ = ∫⁻ w, ‖G w‖ₑ ^ 2 := by
        rw [← eLpNorm_two_sq _ _ (Lp.aestronglyMeasurable G), Lp.enorm_def]
    _ = ∫⁻ v, ‖f v‖ₑ ^ 2 := lintegral_congr_ae (h2.coeFn_toLp.mono fun x hx ↦ by simp only [hG, hx])

/-- Plancherel's theorem for functions in `L¹ ∩ L²`. -/
theorem plancherel_fi (u : (ι → ℝ) → ℂ) (h1 : Integrable u) (h2 : MemLp u 2 volume) :
    ∫⁻ y : ι → ℝ,
      ‖∫ ξ, u ξ * Complex.exp (((2 * Real.pi * ∑ j, y j * ξ j : ℝ) : ℂ) * Complex.I)‖ₑ ^ 2 =
      ∫⁻ ξ, ‖u ξ‖ₑ ^ 2 := by
  have hp := PiLp.volume_preserving_ofLp ι
  have h3 := plancherel_euclid (fun v : EuclideanSpace ℝ ι ↦ u (WithLp.ofLp v))
    (hp.integrable_comp_of_integrable h1) (h2.comp_measurePreserving hp)
  rw [hp.lintegral_comp_emb ofLp_embedding fun ξ ↦ ‖u ξ‖ₑ ^ 2] at h3
  rw [← h3, ← hp.lintegral_comp_emb ofLp_embedding]
  exact lintegral_congr fun v ↦ by rw [fi_eq]

/-- The other sign. -/
theorem plancherel_ff (u : (ι → ℝ) → ℂ) (h1 : Integrable u) (h2 : MemLp u 2 volume) :
    ∫⁻ y : ι → ℝ,
      ‖∫ ξ, u ξ * Complex.exp (((-(2 * Real.pi * ∑ j, ξ j * y j) : ℝ) : ℂ) * Complex.I)‖ₑ ^ 2 =
      ∫⁻ ξ, ‖u ξ‖ₑ ^ 2 := by
  rw [← plancherel_fi u h1 h2, ← lintegral_neg_eq_self (μ := (volume : Measure (ι → ℝ)))]
  refine lintegral_congr fun y ↦ ?_
  congr 3
  funext ξ
  congr 4
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_neg, neg_mul, mul_comm]

/-- A smooth function with compact support is the inverse transform of a rapidly decreasing function. -/
theorem bump_fourier (χ : (ι → ℝ) → ℂ) (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ Φ : (ι → ℝ) → ℂ, Continuous Φ ∧
      (∀ l : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ η, ‖Φ η‖ ≤ C * (1 + ‖η‖) ^ (-(l : ℝ))) ∧
      (∀ η, Φ η = ∫ x, χ x *
        Complex.exp (((-(2 * Real.pi * ∑ j, x j * η j) : ℝ) : ℂ) * Complex.I)) ∧
      ∀ x, χ x = ∫ η, Φ η *
        Complex.exp (((2 * Real.pi * ∑ j, x j * η j : ℝ) : ℂ) * Complex.I) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  have hs' : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ ι ↦ χ (WithLp.ofLp v) := hs.comp e.contDiff
  have hc' : HasCompactSupport fun v : EuclideanSpace ℝ ι ↦ χ (WithLp.ofLp v) :=
    hc.comp_homeomorph e.toHomeomorph
  set φ : SchwartzMap (EuclideanSpace ℝ ι) ℂ := hc'.toSchwartzMap hs' with hφ
  refine ⟨fun η ↦ (𝓕 φ) (WithLp.toLp 2 η), (𝓕 φ).continuous.comp (PiLp.continuous_toLp 2 _),
    fun l ↦ ?_, fun η ↦ (ff_eq χ η).symm, fun x ↦ ?_⟩
  · set C := 2 ^ l * (Finset.Iic (l, 0)).sup
      (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℝ m.1 m.2) (𝓕 φ) with hC
    have hb : ∀ v, (1 + ‖v‖) ^ l * ‖(𝓕 φ) v‖ ≤ C := fun v ↦ by
      have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (l, 0)) (k := l) (n := 0)
        le_rfl le_rfl (𝓕 φ) v
      rwa [norm_iteratedFDeriv_zero] at this
    have hC0 : 0 ≤ C := le_trans (by positivity) (hb 0)
    refine ⟨C + 1, by positivity, fun η ↦ ?_⟩
    have h1 : ‖η‖ ≤ ‖WithLp.toLp 2 η‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦
      PiLp.norm_apply_le (WithLp.toLp 2 η) i
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), mul_comm]
    calc (1 + ‖η‖) ^ l * ‖(𝓕 φ) (WithLp.toLp 2 η)‖
        ≤ (1 + ‖WithLp.toLp 2 η‖) ^ l * ‖(𝓕 φ) (WithLp.toLp 2 η)‖ := by gcongr
      _ ≤ C + 1 := (hb _).trans (by linarith)
  · rw [fi_eq]
    have h1 : (𝓕⁻ (𝓕 φ)) (WithLp.toLp 2 x) = φ (WithLp.toLp 2 x) := by
      rw [fourierInv_fourier_eq]
    rw [SchwartzMap.fourierInv_coe] at h1
    exact h1.symm

/-- The transform of a smooth function with compact support has a rapidly decreasing derivative. -/
theorem bump_fourier_deriv (χ : (ι → ℝ) → ℂ) (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (Φ : (ι → ℝ) → ℂ) (hΦ : ∀ η, Φ η = ∫ x, χ x *
      Complex.exp (((-(2 * Real.pi * ∑ j, x j * η j) : ℝ) : ℂ) * Complex.I)) (l : ℕ) :
    Differentiable ℝ Φ ∧
      ∃ C : ℝ, 0 < C ∧ ∀ η, ‖fderiv ℝ Φ η‖ ≤ C * (1 + ‖η‖) ^ (-(l : ℝ)) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  have hs' : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ ι ↦ χ (WithLp.ofLp v) := hs.comp e.contDiff
  have hc' : HasCompactSupport fun v : EuclideanSpace ℝ ι ↦ χ (WithLp.ofLp v) :=
    hc.comp_homeomorph e.toHomeomorph
  set φ : SchwartzMap (EuclideanSpace ℝ ι) ℂ := hc'.toSchwartzMap hs' with hφ
  set ψ : SchwartzMap (EuclideanSpace ℝ ι) ℂ := 𝓕 φ with hψ
  let T : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι := e.symm
  have hΦT : Φ = fun η ↦ ψ (T η) := funext fun η ↦ (hΦ η).trans (ff_eq χ η)
  have hd : Differentiable ℝ ψ := ψ.differentiable
  have hfd : ∀ η, fderiv ℝ Φ η = (fderiv ℝ ψ (T η)).comp T := fun η ↦ by
    rw [hΦT]
    exact ((hd (T η)).hasFDerivAt.comp η T.hasFDerivAt).fderiv
  refine ⟨by rw [hΦT]; exact hd.comp T.differentiable, ?_⟩
  set C := 2 ^ l * (Finset.Iic (l, 1)).sup
    (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℝ m.1 m.2) ψ with hC
  have hb : ∀ v, (1 + ‖v‖) ^ l * ‖fderiv ℝ ψ v‖ ≤ C := fun v ↦ by
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (l, 1)) (k := l) (n := 1)
      le_rfl le_rfl ψ v
    rwa [norm_iteratedFDeriv_one] at this
  have hC0 : 0 ≤ C := le_trans (by positivity) (hb 0)
  refine ⟨C * ‖T‖ + 1, by positivity, fun η ↦ ?_⟩
  have h1 : ‖η‖ ≤ ‖T η‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦
    PiLp.norm_apply_le (WithLp.toLp 2 η) i
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), mul_comm, hfd]
  calc (1 + ‖η‖) ^ l * ‖(fderiv ℝ ψ (T η)).comp T‖
      ≤ (1 + ‖T η‖) ^ l * (‖fderiv ℝ ψ (T η)‖ * ‖T‖) := by
        gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
    _ = (1 + ‖T η‖) ^ l * ‖fderiv ℝ ψ (T η)‖ * ‖T‖ := by ring
    _ ≤ C * ‖T‖ := by gcongr; exact hb _
    _ ≤ C * ‖T‖ + 1 := by linarith

/-- Rapid decrease gives integrability. -/
theorem integrable_of_decay {Φ : (ι → ℝ) → ℂ} (hΦ : Continuous Φ) {C : ℝ} {l : ℕ}
    (hl : Fintype.card ι < l) (h : ∀ η, ‖Φ η‖ ≤ C * (1 + ‖η‖) ^ (-(l : ℝ))) : Integrable Φ := by
  have h1 : Integrable fun η : ι → ℝ ↦ (1 + ‖η‖) ^ (-(l : ℝ)) :=
    integrable_one_add_norm (by rw [Module.finrank_fintype_fun_eq_card]; exact_mod_cast hl)
  exact (h1.const_mul C).mono' hΦ.aestronglyMeasurable (ae_of_all _ h)

/-- The transform of a measure with a density. -/
theorem ft_withDensity (g : (ι → ℝ) → ℝ≥0∞) (hg : Measurable g) (h1 : ∫⁻ x, g x ≠ ⊤) (ξ : ι → ℝ) :
    ft (volume.withDensity g) ξ = ∫ x, ((g x).toReal : ℂ) *
      Complex.exp (((-(2 * Real.pi * ∑ i, x i * ξ i) : ℝ) : ℂ) * Complex.I) := by
  rw [ft, integral_withDensity_eq_integral_toReal_smul hg (ae_lt_top hg h1)]
  rfl

end NullSec
