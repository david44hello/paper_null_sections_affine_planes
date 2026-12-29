-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Energy
public import NullSections.Smooth

/-!
# The Gaussian pairing of two projections

Its Fourier form and the existence of its limit.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

/-- The Gaussian pairing of the projections of two measures at scale `2⁻ᴺ`. -/
noncomputable def pair (N : ℕ) (A : M → κ → ℝ) (α ρ : Measure (κ ⊕ M → ℝ)) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ z, ENNReal.ofReal ((2 : ℝ) ^ (N * dm M) *
    Real.exp (-Real.pi * ((4 : ℝ) ^ N * nsq (PA A (x - z))))) ∂ρ ∂α

private theorem pair_kernel_le (N : ℕ) (A : M → κ → ℝ) (x z : κ ⊕ M → ℝ) :
    (2 : ℝ) ^ (N * dm M) * Real.exp (-Real.pi * ((4 : ℝ) ^ N * nsq (PA A (x - z)))) ≤
      (2 : ℝ) ^ (N * dm M) := by
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  have := nsq_nonneg (PA A (x - z))
  have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ N * nsq (PA A (x - z)) := by positivity
  nlinarith [Real.pi_pos]

private theorem continuous_pair_kernel (N : ℕ) (A : M → κ → ℝ) :
    Continuous fun p : (κ ⊕ M → ℝ) × (κ ⊕ M → ℝ) ↦
      (2 : ℝ) ^ (N * dm M) * Real.exp (-Real.pi * ((4 : ℝ) ^ N * nsq (PA A (p.1 - p.2)))) := by
  unfold nsq PA
  simp only [Pi.sub_apply]
  fun_prop

/-- The pairing as an integral of real numbers. -/
private theorem pair_real (N : ℕ) (A : M → κ → ℝ) (α ρ : Measure (κ ⊕ M → ℝ)) [IsFiniteMeasure α]
    [IsFiniteMeasure ρ] : pair N A α ρ = ENNReal.ofReal (∫ x, ∫ z, (2 : ℝ) ^ (N * dm M) *
      Real.exp (-Real.pi * ((4 : ℝ) ^ N * nsq (PA A (x - z)))) ∂ρ ∂α) := by
  have hc := continuous_pair_kernel (M := M) (κ := κ) N A
  have hi : Integrable (fun p : (κ ⊕ M → ℝ) × (κ ⊕ M → ℝ) ↦ (2 : ℝ) ^ (N * dm M) *
      Real.exp (-Real.pi * ((4 : ℝ) ^ N * nsq (PA A (p.1 - p.2))))) (α.prod ρ) :=
    (integrable_const ((2 : ℝ) ^ (N * dm M))).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pair_kernel_le N A p.1 p.2)
  rw [← integral_prod _ hi, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun p ↦ by positivity), lintegral_prod _ hc.measurable.ennreal_ofReal.aemeasurable]
  rfl

/-- The double integral of a function of the difference of the projections. -/
private theorem push_integral (A : M → κ → ℝ) (α ρ : Measure (κ ⊕ M → ℝ)) [IsFiniteMeasure α]
    [IsFiniteMeasure ρ] (k : (M → ℝ) → ℝ) (hk : Continuous k) (c : ℝ) (hc : ∀ y, ‖k y‖ ≤ c) :
    ∫ x, ∫ z, k (x - z) ∂(ρ.map (PA A)) ∂(α.map (PA A)) = ∫ x, ∫ z, k (PA A (x - z)) ∂ρ ∂α := by
  have hP := (continuous_PA A).measurable.aemeasurable (μ := ρ)
  have hP' := (continuous_PA A).measurable.aemeasurable (μ := α)
  have h1 : ∀ y : M → ℝ, Continuous fun z ↦ k (y - z) := fun y ↦
    hk.comp (continuous_const.sub continuous_id)
  have h2 : ∀ z : M → ℝ, Continuous fun y ↦ k (y - z) := fun z ↦
    hk.comp (continuous_id.sub continuous_const)
  have hin : ∀ y : M → ℝ, ∫ z, k (y - z) ∂(ρ.map (PA A)) = ∫ z, k (y - PA A z) ∂ρ :=
    fun y ↦ integral_map hP (h1 y).aestronglyMeasurable
  have hcont : Continuous fun y : M → ℝ ↦ ∫ z, k (y - z) ∂(ρ.map (PA A)) :=
    continuous_of_dominated (bound := fun _ ↦ c) (fun y ↦ (h1 y).aestronglyMeasurable)
      (fun y ↦ ae_of_all _ fun z ↦ hc (y - z)) (integrable_const _) (ae_of_all _ fun z ↦ h2 z)
  rw [integral_map hP' hcont.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [hin, PA_sub]

theorem pair_eq_ft (N : ℕ) (A : M → κ → ℝ) (α ρ : Measure (κ ⊕ M → ℝ)) [IsFiniteMeasure α]
    [IsFiniteMeasure ρ] :
    (((pair N A α ρ).toReal : ℝ) : ℂ) = ∫ ζ, ft α (PAt A ζ) * (starRingEnd ℂ) (ft ρ (PAt A ζ)) *
      (Real.exp (-Real.pi * ((4 : ℝ)⁻¹ ^ N * nsq ζ)) : ℝ) := by
  have hc := continuous_pair_kernel (M := M) (κ := κ) N A
  have ht : (0 : ℝ) < (2 : ℝ)⁻¹ ^ N := by positivity
  have h := pairing_eq_fourier (α.map (PA A)) (ρ.map (PA A)) ((2 : ℝ)⁻¹ ^ N) ht
  have e1 : ((2 : ℝ)⁻¹ ^ N) ^ (-dm M) = (2 : ℝ) ^ (N * dm M) := by
    rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
      ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  have e2 : (((2 : ℝ)⁻¹ ^ N) ^ 2) = (4 : ℝ)⁻¹ ^ N := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e3 : ∀ y : ℝ, y / (4 : ℝ)⁻¹ ^ N = (4 : ℝ) ^ N * y := fun y ↦ by
    rw [inv_pow, div_inv_eq_mul, mul_comm]
  simp only [e1, e2, e3, ft_map_PA] at h
  rw [← h, pair_real, ENNReal.toReal_ofReal (integral_nonneg fun x ↦
    integral_nonneg fun z ↦ by positivity)]
  congr 1
  have hk : Continuous fun y : M → ℝ ↦
      (2 : ℝ) ^ (N * dm M) * Real.exp (-Real.pi * ((4 : ℝ) ^ N * nsq y)) := by
    unfold nsq; fun_prop
  refine (push_integral A α ρ _ hk ((2 : ℝ) ^ (N * dm M)) fun y ↦ ?_).symm
  rw [Real.norm_of_nonneg (by positivity)]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ N * nsq y := mul_nonneg (by positivity) (nsq_nonneg _)
  nlinarith [Real.pi_pos]

theorem pair_ne_top (N : ℕ) (A : M → κ → ℝ) (α ρ : Measure (κ ⊕ M → ℝ)) [IsFiniteMeasure α]
    [IsFiniteMeasure ρ] : pair N A α ρ ≠ ∞ := by
  rw [pair_real]
  exact ENNReal.ofReal_ne_top

theorem pair_le_ft (N : ℕ) (A : M → κ → ℝ) (α ρ : Measure (κ ⊕ M → ℝ)) [IsFiniteMeasure ρ]
    (hα : α univ ≤ 1) : pair N A α ρ ≤ ∫⁻ ζ, ‖ft ρ (PAt A ζ)‖ₑ := by
  have hαf : IsFiniteMeasure α := ⟨hα.trans_lt ENNReal.one_lt_top⟩
  have h1 : pair N A α ρ = ‖(((pair N A α ρ).toReal : ℝ) : ℂ)‖ₑ := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (pair_ne_top N A α ρ)]
  rw [h1, pair_eq_ft]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun ζ ↦ ?_)
  have h2 : ‖ft α (PAt A ζ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (norm_ft_le α _)).trans ?_
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact hα
  have h3 : ‖((Real.exp (-Real.pi * ((4 : ℝ)⁻¹ ^ N * nsq ζ)) : ℝ) : ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)
    have h4 : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ N * nsq ζ := mul_nonneg (by positivity) (nsq_nonneg _)
    nlinarith [Real.pi_pos]
  rw [enorm_mul, enorm_mul, RCLike.enorm_conj]
  calc _ ≤ 1 * ‖ft ρ (PAt A ζ)‖ₑ * 1 := by gcongr
    _ = _ := by rw [one_mul, mul_one]

private theorem norm_zeta_le (A : M → κ → ℝ) (ζ : M → ℝ) : ‖ζ‖ ≤ ‖PAt A ζ‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a ↦ norm_le_pi_norm (PAt A ζ) (Sum.inr a)

private theorem continuous_PAt (A : M → κ → ℝ) : Continuous (PAt A) :=
  continuous_PAt₂.comp (Continuous.prodMk_right A)

/-- For almost every matrix the transform along the plane is integrable. -/
theorem ae_integrable_ft (b C θ s Cρ R : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (hCρ : 0 ≤ Cρ) (h0 : 0 ≤ θ)
    (h2 : θ < dm κ) (hs : 2 * dm M + θ < s)
    (ω : Measure (M → κ → ℝ)) [IsFiniteMeasure ω] (hbox : ω (closedBall 0 b)ᶜ = 0)
    (hgr : Growth ω (dm M * dm κ - θ) C)
    (ρ : Measure (κ ⊕ M → ℝ)) [IsFiniteMeasure ρ] (hρR : ρ (closedBall 0 R)ᶜ = 0)
    (hρ : Growth ρ s Cρ) :
    ∀ᵐ A ∂ω, ∫⁻ ζ, ‖ft ρ (PAt A ζ)‖ₑ ≠ ∞ := by
  have hm0 : 0 ≤ dm M := Nat.cast_nonneg _
  obtain ⟨β, hβ1, hβ2⟩ := exists_between (show dm M < s - dm M - θ by linarith)
  have hβ0 : 0 ≤ β := by linarith
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨C₁, hC₁, h1⟩ := restrict_gen (M := M) (κ := κ) b C θ R β hb hC h0 h2 hβ0
  have hn : dm (κ ⊕ M) = dm κ + dm M := by simp [dm]
  obtain ⟨C₂, hC₂, h3⟩ := weighted_energy (ι := κ ⊕ M) R s Cρ (β - (dm κ - θ)) hCρ hs0
    (by rw [hn]; linarith)
  let φ : (M → ℝ) → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal ((1 + ‖ζ‖) ^ β)
  let ψ : (κ ⊕ M → ℝ) → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal ((1 + ‖ξ‖) ^ β)
  have hφ : Measurable φ := by
    have : Measurable fun ζ : M → ℝ ↦ (1 + ‖ζ‖) ^ β := by fun_prop
    exact this.ennreal_ofReal
  have hψ : Measurable ψ := by
    have : Measurable fun ζ : κ ⊕ M → ℝ ↦ (1 + ‖ζ‖) ^ β := by fun_prop
    exact this.ennreal_ofReal
  have hw : ∀ A ∈ closedBall (0 : M → κ → ℝ) b, ∀ ζ ξ,
      φ ζ ≤ ψ ξ * ENNReal.ofReal ((1 + ‖ξ - PAt A ζ‖) ^ β) := by
    intro A _ ζ ξ
    simp only [φ, ψ]
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hβ0)
    have h4 := norm_zeta_le A ζ
    have h5 : ‖PAt A ζ‖ ≤ ‖ξ‖ + ‖ξ - PAt A ζ‖ := by
      have := norm_sub_le ξ (ξ - PAt A ζ)
      rwa [sub_sub_cancel] at this
    nlinarith [norm_nonneg ξ, norm_nonneg (ξ - PAt A ζ)]
  have hmain := h1 ω inferInstance hbox hgr ρ inferInstance hρR φ ψ hφ hψ hw
  have hfin : ∫⁻ A, (∫⁻ ζ, φ ζ * ‖ft ρ (PAt A ζ)‖ₑ ^ 2) ∂ω ≠ ∞ := by
    refine (hmain.trans_lt ?_).ne
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt (le_of_eq ?_)
      ((h3 ρ inferInstance hρR hρ).trans_lt ENNReal.ofReal_lt_top))
    refine lintegral_congr fun ξ ↦ ?_
    simp only [ψ]
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by positivity), mul_comm]
    congr 3
  have hjm : Measurable fun q : (M → κ → ℝ) × (M → ℝ) ↦ φ q.2 * ‖ft ρ (PAt q.1 q.2)‖ₑ ^ 2 :=
    (hφ.comp measurable_snd).mul
      (((continuous_ft ρ).comp continuous_PAt₂).measurable.enorm.pow_const 2)
  have hae := ae_lt_top hjm.lintegral_prod_right' hfin
  let v : (M → ℝ) → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal ((1 + ‖ζ‖) ^ (-(β / 2)))
  let v' : (M → ℝ) → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal ((1 + ‖ζ‖) ^ (β / 2))
  have hv : Measurable v := by
    have : Measurable fun ζ : M → ℝ ↦ (1 + ‖ζ‖) ^ (-(β / 2)) := by fun_prop
    exact this.ennreal_ofReal
  have hv' : Measurable v' := by
    have : Measurable fun ζ : M → ℝ ↦ (1 + ‖ζ‖) ^ (β / 2) := by fun_prop
    exact this.ennreal_ofReal
  have hvv : ∀ ζ, v ζ * v' ζ = 1 := fun ζ ↦ by
    simp only [v, v']
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by positivity), neg_add_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  have hv2 : ∫⁻ ζ, v ζ ^ 2 ≠ ∞ := by
    have h4 : Integrable fun ζ : M → ℝ ↦ (1 + ‖ζ‖) ^ (-β) :=
      integrable_one_add_norm (by rw [Module.finrank_fintype_fun_eq_card]; exact hβ1)
    have h5 : ∀ ζ, v ζ ^ 2 = ENNReal.ofReal ((1 + ‖ζ‖) ^ (-β)) := fun ζ ↦ by
      simp only [v]
      rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 2; push_cast; ring
    simp only [h5]
    exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun η ↦ by positivity)).1 h4.2).ne
  have hv2' : ∀ ζ, v' ζ ^ 2 = φ ζ := fun ζ ↦ by
    simp only [v', φ]
    rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 2; push_cast; ring
  filter_upwards [hae] with A hA
  have hm : Measurable fun ζ ↦ ‖ft ρ (PAt A ζ)‖ₑ :=
    ((continuous_ft ρ).comp (continuous_PAt A)).measurable.enorm
  have hcs := cs_lintegral (volume : Measure (M → ℝ)) hv.aemeasurable (hv'.mul hm).aemeasurable
  have e1 : ∀ ζ, v ζ * (v' * fun ζ ↦ ‖ft ρ (PAt A ζ)‖ₑ) ζ = ‖ft ρ (PAt A ζ)‖ₑ := fun ζ ↦ by
    rw [Pi.mul_apply, ← mul_assoc, hvv, one_mul]
  have e2 : ∀ ζ, (v' * fun ζ ↦ ‖ft ρ (PAt A ζ)‖ₑ) ζ ^ 2 = φ ζ * ‖ft ρ (PAt A ζ)‖ₑ ^ 2 :=
    fun ζ ↦ by rw [Pi.mul_apply, mul_pow, hv2']
  simp only [e1, e2] at hcs
  intro htop
  rw [htop] at hcs
  exact (hcs.trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hv2) hA)).ne (by simp)

theorem pair_converges (b C θ s Cρ R : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (hCρ : 0 ≤ Cρ) (h0 : 0 ≤ θ)
    (h2 : θ < dm κ) (hs : 2 * dm M + θ < s)
    (ω : Measure (M → κ → ℝ)) [IsFiniteMeasure ω] (hbox : ω (closedBall 0 b)ᶜ = 0)
    (hgr : Growth ω (dm M * dm κ - θ) C)
    (σ : Kernel (M → κ → ℝ) (κ ⊕ M → ℝ)) (hσ1 : ∀ A, σ A univ ≤ 1)
    (ρ : Measure (κ ⊕ M → ℝ)) [IsFiniteMeasure ρ] (hρR : ρ (closedBall 0 R)ᶜ = 0)
    (hρ : Growth ρ s Cρ) :
    ∀ᵐ A ∂ω, ∃ c : ℝ≥0∞, Tendsto (fun N : ℕ ↦ pair N A (σ A) ρ) atTop (𝓝 c) := by
  filter_upwards [ae_integrable_ft b C θ s Cρ R hb hC hCρ h0 h2 hs ω hbox hgr ρ hρR hρ] with A hA
  have hσf : IsFiniteMeasure (σ A) := ⟨(hσ1 A).trans_lt ENNReal.one_lt_top⟩
  have hc1 : Continuous fun ζ ↦ ft (σ A) (PAt A ζ) := (continuous_ft _).comp (continuous_PAt A)
  have hc2 : Continuous fun ζ ↦ ft ρ (PAt A ζ) := (continuous_ft _).comp (continuous_PAt A)
  have hint : Integrable fun ζ ↦ ft ρ (PAt A ζ) :=
    ⟨hc2.aestronglyMeasurable, lt_top_iff_ne_top.2 hA⟩
  have hexp : ∀ (N : ℕ) (ζ : M → ℝ), Real.exp (-Real.pi * ((4 : ℝ)⁻¹ ^ N * nsq ζ)) ≤ 1 := by
    intro N ζ
    refine Real.exp_le_one_iff.2 ?_
    have h4 : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ N * nsq ζ := mul_nonneg (by positivity) (nsq_nonneg _)
    nlinarith [Real.pi_pos]
  have hlim := tendsto_integral_of_dominated_convergence (μ := (volume : Measure (M → ℝ)))
    (F := fun (N : ℕ) ζ ↦ ft (σ A) (PAt A ζ) * (starRingEnd ℂ) (ft ρ (PAt A ζ)) *
      (Real.exp (-Real.pi * ((4 : ℝ)⁻¹ ^ N * nsq ζ)) : ℝ))
    (f := fun ζ ↦ ft (σ A) (PAt A ζ) * (starRingEnd ℂ) (ft ρ (PAt A ζ)) * ((1 : ℝ) : ℂ))
    (fun ζ ↦ ((σ A) univ).toReal * ‖ft ρ (PAt A ζ)‖)
    (fun N ↦ by
      have : Continuous fun ζ : M → ℝ ↦
          ((Real.exp (-Real.pi * ((4 : ℝ)⁻¹ ^ N * nsq ζ)) : ℝ) : ℂ) := by
        unfold nsq; fun_prop
      exact ((hc1.mul (Complex.continuous_conj.comp hc2)).mul this).aestronglyMeasurable)
    (hint.norm.const_mul _)
    (fun N ↦ ae_of_all _ fun ζ ↦ by
      rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      calc _ ≤ ((σ A) univ).toReal * ‖ft ρ (PAt A ζ)‖ * 1 := by
            gcongr
            · exact norm_ft_le _ _
            · exact hexp N ζ
        _ = _ := mul_one _)
    (ae_of_all _ fun ζ ↦ by
      refine Tendsto.const_mul _ ((Complex.continuous_ofReal.tendsto 1).comp ?_)
      have h5 : Tendsto (fun N : ℕ ↦ -Real.pi * ((4 : ℝ)⁻¹ ^ N * nsq ζ)) atTop (𝓝 0) := by
        have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4 : ℝ)⁻¹) (by norm_num)
          (by norm_num)).mul_const (nsq ζ)).const_mul (-Real.pi)
        simpa using this
      have h6 := (Real.continuous_exp.tendsto 0).comp h5
      rw [Real.exp_zero] at h6
      exact h6)
  set z := ∫ ζ, ft (σ A) (PAt A ζ) * (starRingEnd ℂ) (ft ρ (PAt A ζ)) * ((1 : ℝ) : ℂ) with hz
  refine ⟨ENNReal.ofReal z.re, ?_⟩
  have h7 := ENNReal.tendsto_ofReal ((Complex.continuous_re.tendsto z).comp hlim)
  refine h7.congr fun N ↦ ?_
  simp only [Function.comp]
  rw [← pair_eq_ft N A (σ A) ρ, Complex.ofReal_re, ENNReal.ofReal_toReal (pair_ne_top _ _ _ _)]

theorem measurable_pair (N : ℕ) (σ : Kernel (M → κ → ℝ) (κ ⊕ M → ℝ)) [IsSFiniteKernel σ]
    (ρ : Measure (κ ⊕ M → ℝ)) [SFinite ρ] : Measurable fun A ↦ pair N A (σ A) ρ := by
  have h1 : Continuous fun r : ((M → κ → ℝ) × (κ ⊕ M → ℝ)) × (κ ⊕ M → ℝ) ↦
      (2 : ℝ) ^ (N * dm M) * Real.exp (-Real.pi * ((4 : ℝ) ^ N * nsq (PA r.1.1 (r.1.2 - r.2)))) := by
    have h2 : Continuous fun r : ((M → κ → ℝ) × (κ ⊕ M → ℝ)) × (κ ⊕ M → ℝ) ↦
        PA r.1.1 (r.1.2 - r.2) := continuous_PA₂.comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).sub continuous_snd))
    unfold nsq
    fun_prop
  have h3 : Measurable fun q : (M → κ → ℝ) × (κ ⊕ M → ℝ) ↦ ∫⁻ z, ENNReal.ofReal
      ((2 : ℝ) ^ (N * dm M) * Real.exp (-Real.pi * ((4 : ℝ) ^ N * nsq (PA q.1 (q.2 - z))))) ∂ρ :=
    Measurable.lintegral_prod_right' h1.measurable.ennreal_ofReal
  exact Measurable.lintegral_kernel_prod_right' h3

end NullSec
