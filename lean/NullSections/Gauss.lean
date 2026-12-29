-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Core

/-!
# Gaussian pairings on the Fourier side

The Gaussian pairing of two finite measures is a Fourier integral.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

private theorem norm_char (c : ℝ) : ‖Complex.exp ((c : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I c

private theorem continuous_char :
    Continuous fun p : (ι → ℝ) × (ι → ℝ) ↦
      Complex.exp (((-(2 * Real.pi * ∑ i, p.1 i * p.2 i) : ℝ) : ℂ) * Complex.I) := by
  fun_prop

private theorem integrable_char (ρ : Measure (ι → ℝ)) [IsFiniteMeasure ρ] (ξ : ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦
      Complex.exp (((-(2 * Real.pi * ∑ i, x i * ξ i) : ℝ) : ℂ) * Complex.I)) ρ := by
  refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun x ↦ (norm_char _).le)
  exact (continuous_char.comp (Continuous.prodMk_left ξ)).aestronglyMeasurable

private theorem ft_map {ι' : Type*} [Fintype ι'] (ρ : Measure (ι → ℝ)) (T : (ι → ℝ) → (ι' → ℝ))
    (hT : Continuous T) (ξ : ι' → ℝ) : ft (ρ.map T) ξ =
      ∫ z, Complex.exp (((-(2 * Real.pi * ∑ i, T z i * ξ i) : ℝ) : ℂ) * Complex.I) ∂ρ :=
  integral_map hT.measurable.aemeasurable
    (continuous_char.comp (Continuous.prodMk_left ξ)).aestronglyMeasurable

theorem continuous_ft (ρ : Measure (ι → ℝ)) [IsFiniteMeasure ρ] : Continuous (ft ρ) := by
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) (fun ξ ↦ ?_) (fun ξ ↦ ?_)
    (integrable_const _) (ae_of_all _ fun x ↦ ?_)
  · exact (continuous_char.comp (Continuous.prodMk_left ξ)).aestronglyMeasurable
  · exact ae_of_all _ fun x ↦ (norm_char _).le
  · exact continuous_char.comp (Continuous.prodMk_right x)

theorem norm_ft_le (ρ : Measure (ι → ℝ)) [IsFiniteMeasure ρ] (ξ : ι → ℝ) :
    ‖ft ρ ξ‖ ≤ (ρ univ).toReal := by
  refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun x ↦ (norm_char _).le)).trans ?_
  simp [Measure.real]

theorem ft_map_PA (ρ : Measure (κ ⊕ M → ℝ)) [IsFiniteMeasure ρ] (A : M → κ → ℝ) (ζ : M → ℝ) :
    ft (ρ.map (PA A)) ζ = ft ρ (PAt A ζ) := by
  rw [ft_map ρ _ (continuous_PA A), ft]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  have h : ∑ i, PA A z i * ζ i = ∑ i, z i * PAt A ζ i := by
    simp only [PA, PAt, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sub_mul,
      Finset.sum_sub_distrib, Finset.sum_mul, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    rw [Finset.sum_comm, sub_eq_neg_add]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  simp only [h]

/-- The transpose of `T_D`. -/
theorem ft_map_TD (ρ : Measure ((I ⊕ L) ⊕ M → ℝ)) [IsFiniteMeasure ρ] (D : I ⊕ M → L → ℝ)
    (ξ : I ⊕ M → ℝ) :
    ft (ρ.map (TD D)) ξ = ft ρ (Sum.elim (Sum.elim (fun i ↦ ξ (Sum.inl i))
      (fun l ↦ -∑ i, D i l * ξ i)) (fun a ↦ ξ (Sum.inr a))) := by
  rw [ft_map ρ _ (continuous_TD D), ft]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  have h : ∑ i, TD D z i * ξ i = ∑ i, z i * (Sum.elim (Sum.elim (fun i ↦ ξ (Sum.inl i))
      (fun l ↦ -∑ i, D i l * ξ i)) (fun a ↦ ξ (Sum.inr a)) : (I ⊕ L) ⊕ M → ℝ) i := by
    simp only [TD, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sub_mul,
      Finset.sum_sub_distrib, Finset.sum_mul, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum,
      mul_add, Finset.sum_add_distrib]
    have h1 : ∑ x : I, ∑ l : L, D (Sum.inl x) l * z (Sum.inl (Sum.inr l)) * ξ (Sum.inl x) =
        ∑ l : L, ∑ x : I, z (Sum.inl (Sum.inr l)) * (D (Sum.inl x) l * ξ (Sum.inl x)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    have h2 : ∑ x : M, ∑ l : L, D (Sum.inr x) l * z (Sum.inl (Sum.inr l)) * ξ (Sum.inr x) =
        ∑ l : L, ∑ x : M, z (Sum.inl (Sum.inr l)) * (D (Sum.inr x) l * ξ (Sum.inr x)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    rw [h1, h2]
    ring
  simp only [h]

private theorem gauss_one (t : ℝ) (ht : 0 < t) (w : ℝ) :
    ∫ ζ : ℝ, Complex.exp (((-(2 * Real.pi * (w * ζ)) : ℝ) : ℂ) * Complex.I) *
      ((Real.exp (-Real.pi * (t * ζ) ^ 2) : ℝ) : ℂ) =
      ((t⁻¹ * Real.exp (-Real.pi * (w / t) ^ 2) : ℝ) : ℂ) := by
  have hb : 0 < ((Real.pi * t ^ 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; positivity
  have h := fourierIntegral_gaussian hb ((-(2 * Real.pi * w) : ℝ) : ℂ)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hl : ∀ ζ : ℝ, Complex.exp (((-(2 * Real.pi * (w * ζ)) : ℝ) : ℂ) * Complex.I) *
      ((Real.exp (-Real.pi * (t * ζ) ^ 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * ((-(2 * Real.pi * w) : ℝ) : ℂ) * ζ) *
        Complex.exp (-((Real.pi * t ^ 2 : ℝ) : ℂ) * ζ ^ 2) := fun ζ ↦ by
    rw [Complex.ofReal_exp]
    congr 2 <;> push_cast <;> ring
  simp only [hl]
  rw [h]
  have h1 : ((Real.pi : ℂ) / ((Real.pi * t ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((t⁻¹ : ℝ) : ℂ) := by
    have h2 : (Real.pi : ℂ) / ((Real.pi * t ^ 2 : ℝ) : ℂ) = (((t⁻¹) ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp
    rw [h2, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  rw [h1]
  push_cast
  congr 2
  field_simp
  ring

private theorem gauss_all (t : ι → ℝ) (ht : ∀ i, 0 < t i) (w : ι → ℝ) :
    ∫ ζ : ι → ℝ, Complex.exp (((-(2 * Real.pi * ∑ i, w i * ζ i) : ℝ) : ℂ) * Complex.I) *
      ((Real.exp (-Real.pi * ∑ i, (t i * ζ i) ^ 2) : ℝ) : ℂ) =
      (((∏ i, (t i)⁻¹) * Real.exp (-Real.pi * ∑ i, (w i / t i) ^ 2) : ℝ) : ℂ) := by
  have h : ∀ ζ : ι → ℝ, Complex.exp (((-(2 * Real.pi * ∑ i, w i * ζ i) : ℝ) : ℂ) * Complex.I) *
      ((Real.exp (-Real.pi * ∑ i, (t i * ζ i) ^ 2) : ℝ) : ℂ) =
      ∏ i, (Complex.exp (((-(2 * Real.pi * (w i * ζ i)) : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-Real.pi * (t i * ζ i) ^ 2) : ℝ) : ℂ)) := fun ζ ↦ by
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.ofReal_prod, ← Real.exp_sum,
      ← Finset.sum_mul, ← Complex.ofReal_sum, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
  simp only [h]
  rw [integral_fintype_prod_volume_eq_prod (fun i (z : ℝ) ↦
    Complex.exp (((-(2 * Real.pi * (w i * z)) : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-Real.pi * (t i * z) ^ 2) : ℝ) : ℂ))]
  simp only [fun i ↦ gauss_one (t i) (ht i) (w i)]
  rw [← Complex.ofReal_prod, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]

theorem integrable_gauss (t : ι → ℝ) (ht : ∀ i, 0 < t i) :
    Integrable fun ζ : ι → ℝ ↦ Real.exp (-Real.pi * ∑ i, (t i * ζ i) ^ 2) := by
  have h : ∀ ζ : ι → ℝ, Real.exp (-Real.pi * ∑ i, (t i * ζ i) ^ 2) =
      ∏ i, Real.exp (-(Real.pi * t i ^ 2) * ζ i ^ 2) := fun ζ ↦ by
    rw [← Real.exp_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [h]
  exact Integrable.fintype_prod fun i ↦
    integrable_exp_neg_mul_sq (mul_pos Real.pi_pos (pow_pos (ht i) 2))

/-- The Gaussian pairing with one scale in each coordinate. -/
theorem pairing_scales (ν ρ : Measure (ι → ℝ)) [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (t : ι → ℝ) (ht : ∀ i, 0 < t i) :
    ((∫ x, ∫ y, (∏ i, (t i)⁻¹) * Real.exp (-Real.pi * ∑ i, ((x i - y i) / t i) ^ 2) ∂ρ ∂ν : ℝ) :
        ℂ) =
      ∫ ζ, ft ν ζ * (starRingEnd ℂ) (ft ρ ζ) *
        (Real.exp (-Real.pi * ∑ i, (t i * ζ i) ^ 2) : ℝ) := by
  let e : ((ι → ℝ) × (ι → ℝ)) → (ι → ℝ) → ℂ := fun p ζ ↦
    Complex.exp (((-(2 * Real.pi * ∑ i, (p.1 i - p.2 i) * ζ i) : ℝ) : ℂ) * Complex.I) *
      ((Real.exp (-Real.pi * ∑ i, (t i * ζ i) ^ 2) : ℝ) : ℂ)
  have hcont : Continuous fun q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) ↦ e q.2 q.1 := by
    simp only [e]; fun_prop
  have hint : Integrable (fun q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) ↦ e q.2 q.1)
      ((volume : Measure (ι → ℝ)).prod (ν.prod ρ)) := by
    refine ((integrable_gauss t ht).comp_fst (ν.prod ρ)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    simp only [e, norm_mul, norm_char, one_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
      le_refl]
  have h1 : ∀ ζ : ι → ℝ, ft ν ζ * (starRingEnd ℂ) (ft ρ ζ) *
      ((Real.exp (-Real.pi * ∑ i, (t i * ζ i) ^ 2) : ℝ) : ℂ) = ∫ p, e p ζ ∂(ν.prod ρ) := fun ζ ↦ by
    have h2 : (starRingEnd ℂ) (ft ρ ζ) = ∫ y, (starRingEnd ℂ)
        (Complex.exp (((-(2 * Real.pi * ∑ i, y i * ζ i) : ℝ) : ℂ) * Complex.I)) ∂ρ :=
      integral_conj.symm
    rw [h2, ft, ← integral_prod_mul, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp only [e]
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 2
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, sub_mul, Finset.sum_sub_distrib]
    push_cast
    ring
  simp only [h1]
  rw [integral_integral_swap (f := fun ζ p ↦ e p ζ) hint]
  have h3 : ∀ p : (ι → ℝ) × (ι → ℝ), ∫ ζ, e p ζ =
      (((∏ i, (t i)⁻¹) * Real.exp (-Real.pi * ∑ i, ((p.1 i - p.2 i) / t i) ^ 2) : ℝ) : ℂ) :=
    fun p ↦ gauss_all t ht fun i ↦ p.1 i - p.2 i
  simp only [h3]
  rw [integral_complex_ofReal, integral_prod]
  have hc : Continuous fun p : (ι → ℝ) × (ι → ℝ) ↦
      (∏ i, (t i)⁻¹) * Real.exp (-Real.pi * ∑ i, ((p.1 i - p.2 i) / t i) ^ 2) := by fun_prop
  refine (integrable_const (∏ i, (t i)⁻¹)).mono' hc.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  have hp : 0 ≤ ∏ i, (t i)⁻¹ := Finset.prod_nonneg fun i _ ↦ (inv_pos.2 (ht i)).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (Real.exp_pos _).le)]
  refine mul_le_of_le_one_right hp (Real.exp_le_one_iff.2 ?_)
  have : 0 ≤ ∑ i, ((p.1 i - p.2 i) / t i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  nlinarith [Real.pi_pos]

theorem lintegral_ft_gauss (ρ : Measure (ι → ℝ)) [IsFiniteMeasure ρ] (t : ι → ℝ)
    (ht : ∀ i, 0 < t i) :
    ∫⁻ ξ, ‖ft ρ ξ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, (t i * ξ i) ^ 2)) =
      ENNReal.ofReal (∏ i, (t i)⁻¹) *
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, ((x i - y i) / t i) ^ 2)) ∂ρ ∂ρ := by
  have hp : 0 ≤ ∏ i, (t i)⁻¹ := Finset.prod_nonneg fun i _ ↦ (inv_pos.2 (ht i)).le
  have hreal : ∫ ξ, ‖ft ρ ξ‖ ^ 2 * Real.exp (-Real.pi * ∑ i, (t i * ξ i) ^ 2) =
      ∫ x, ∫ y, (∏ i, (t i)⁻¹) * Real.exp (-Real.pi * ∑ i, ((x i - y i) / t i) ^ 2) ∂ρ ∂ρ := by
    have h := pairing_scales ρ ρ t ht
    have h2 : ∀ ζ : ι → ℝ, ft ρ ζ * (starRingEnd ℂ) (ft ρ ζ) *
        ((Real.exp (-Real.pi * ∑ i, (t i * ζ i) ^ 2) : ℝ) : ℂ) =
        ((‖ft ρ ζ‖ ^ 2 * Real.exp (-Real.pi * ∑ i, (t i * ζ i) ^ 2) : ℝ) : ℂ) := fun ζ ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    simp only [h2] at h
    rw [integral_complex_ofReal] at h
    exact (Complex.ofReal_injective h).symm
  have hint : Integrable fun ξ ↦ ‖ft ρ ξ‖ ^ 2 * Real.exp (-Real.pi * ∑ i, (t i * ξ i) ^ 2) := by
    refine ((integrable_gauss t ht).const_mul ((ρ univ).toReal ^ 2)).mono'
      (((continuous_ft ρ).norm.pow 2).mul (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_ft_le ρ ξ) 2) (Real.exp_pos _).le
  have hl : ∀ ξ, ‖ft ρ ξ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, (t i * ξ i) ^ 2)) =
      ENNReal.ofReal (‖ft ρ ξ‖ ^ 2 * Real.exp (-Real.pi * ∑ i, (t i * ξ i) ^ 2)) := fun ξ ↦ by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [hl]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ξ ↦ by positivity), hreal]
  have hle : ∀ x y : ι → ℝ, Real.exp (-Real.pi * ∑ i, ((x i - y i) / t i) ^ 2) ≤ 1 := fun x y ↦ by
    refine Real.exp_le_one_iff.2 ?_
    have : 0 ≤ ∑ i, ((x i - y i) / t i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    nlinarith [Real.pi_pos]
  have hc : Continuous fun p : (ι → ℝ) × (ι → ℝ) ↦
      Real.exp (-Real.pi * ∑ i, ((p.1 i - p.2 i) / t i) ^ 2) := by fun_prop
  have hi : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦
      Real.exp (-Real.pi * ∑ i, ((p.1 i - p.2 i) / t i) ^ 2)) (ρ.prod ρ) :=
    (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, Real.abs_exp]; exact hle p.1 p.2)
  simp only [integral_const_mul]
  rw [ENNReal.ofReal_mul hp, ← integral_prod _ hi,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun p ↦ (Real.exp_pos _).le),
    lintegral_prod (fun p : (ι → ℝ) × (ι → ℝ) ↦ ENNReal.ofReal
      (Real.exp (-Real.pi * ∑ i, ((p.1 i - p.2 i) / t i) ^ 2)))
      (ENNReal.measurable_ofReal.comp hc.measurable).aemeasurable]

theorem pairing_eq_fourier (ν ρ : Measure (ι → ℝ)) [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (t : ℝ) (ht : 0 < t) :
    ((∫ x, ∫ y, t ^ (-dm ι) * Real.exp (-Real.pi * (nsq (x - y) / t ^ 2)) ∂ρ ∂ν : ℝ) : ℂ) =
      ∫ ζ, ft ν ζ * (starRingEnd ℂ) (ft ρ ζ) * (Real.exp (-Real.pi * (t ^ 2 * nsq ζ)) : ℝ) := by
  have h := pairing_scales ν ρ (fun _ ↦ t) fun _ ↦ ht
  have h1 : ∏ _i : ι, t⁻¹ = t ^ (-dm ι) := by
    rw [Finset.prod_const, Finset.card_univ, Real.rpow_neg ht.le, Real.rpow_natCast, inv_pow]
  have h2 : ∀ x y : ι → ℝ, ∑ i, ((x i - y i) / t) ^ 2 = nsq (x - y) / t ^ 2 := fun x y ↦ by
    simp only [nsq, Pi.sub_apply, div_pow, Finset.sum_div]
  have h3 : ∀ ζ : ι → ℝ, ∑ i, (t * ζ i) ^ 2 = t ^ 2 * nsq ζ := fun ζ ↦ by
    simp only [nsq, mul_pow, Finset.mul_sum]
  simpa only [h1, h2, h3] using h

end NullSec
