-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Dual

/-!
# Truncation keeps the Fourier decay

Differences do not grow under truncation.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

/-- The Gaussian of scale `t` in the difference of two points. -/
@[irreducible] private noncomputable def gs (t : ℝ) (x y : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ _i : ι, t⁻¹) *
    ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, ((x i - y i) / t) ^ 2))

private theorem measurable_gs (t : ℝ) :
    Measurable (Function.uncurry (gs t : (ι → ℝ) → (ι → ℝ) → ℝ≥0∞)) := by
  unfold Function.uncurry gs
  have : Measurable fun p : (ι → ℝ) × (ι → ℝ) ↦
      Real.exp (-Real.pi * ∑ i, ((p.1 i - p.2 i) / t) ^ 2) := by fun_prop
  exact this.ennreal_ofReal.const_mul _

private theorem gs_symm (t : ℝ) (x y : ι → ℝ) : gs t x y = gs t y x := by
  unfold gs
  have h : ∀ i, ((x i - y i) / t) ^ 2 = ((y i - x i) / t) ^ 2 := fun i ↦ by ring
  simp only [h]

private theorem gauss_total : ∫⁻ e : ι → ℝ, ENNReal.ofReal (Real.exp (-Real.pi * nsq e)) = 1 := by
  have h := lintegral_ft_gauss (Measure.dirac (0 : ι → ℝ)) (fun _ ↦ (1 : ℝ)) fun _ ↦ one_pos
  have h1 : ∀ ξ : ι → ℝ, ‖ft (Measure.dirac (0 : ι → ℝ)) ξ‖ₑ = 1 := fun ξ ↦ by
    rw [ft, integral_dirac]
    simp
  simp only [h1, one_pow, one_mul, inv_one, Finset.prod_const_one, ENNReal.ofReal_one] at h
  rw [show (fun e : ι → ℝ ↦ ENNReal.ofReal (Real.exp (-Real.pi * nsq e))) =
    fun ξ ↦ ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, ξ i ^ 2)) from rfl, h]
  simp

/-- The Gaussian of scale `t` has integral one. -/
private theorem lintegral_gs (t : ℝ) (ht : 0 < t) (x : ι → ℝ) : ∫⁻ y, gs t x y = 1 := by
  unfold gs
  have h1 : Measurable fun y : ι → ℝ ↦
      ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, ((x i - y i) / t) ^ 2)) := by fun_prop
  rw [lintegral_const_mul _ h1]
  have h2 := lintegral_affine x ht fun y : ι → ℝ ↦
    ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, ((x i - y i) / t) ^ 2))
  have h3 : ∀ y : ι → ℝ, ∑ i, ((x i - (x + t • y) i) / t) ^ 2 = nsq y := fun y ↦ by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  simp only [h3, gauss_total] at h2
  rw [Finset.prod_const, Finset.card_univ, inv_pow, ← h2]

/-- A double integral against a measure with a density. -/
private theorem density_double (f : (ι → ℝ) → ℝ≥0∞) (hf : Measurable f)
    (e : (ι → ℝ) → (ι → ℝ) → ℝ≥0∞) (he : Measurable (Function.uncurry e)) (c : ℝ≥0∞) :
    c * ∫⁻ x, ∫⁻ y, e x y ∂(volume.withDensity f) ∂(volume.withDensity f) =
      ∫⁻ x, ∫⁻ y, c * e x y * (f x * f y) := by
  have he1 : ∀ x, Measurable (e x) := fun x ↦ he.of_uncurry_left
  have hin : ∀ x, ∫⁻ y, e x y ∂(volume.withDensity f) = ∫⁻ y, f y * e x y := fun x ↦
    lintegral_withDensity_eq_lintegral_mul _ hf (he1 x)
  have hm2 : Measurable (Function.uncurry fun x y ↦ f y * e x y) :=
    (hf.comp measurable_snd).mul he
  have hm3 : Measurable fun x ↦ ∫⁻ y, f y * e x y := hm2.lintegral_prod_right'
  simp only [hin]
  have hout : ∫⁻ x, (∫⁻ y, f y * e x y) ∂(volume.withDensity f) =
      ∫⁻ x, f x * ∫⁻ y, f y * e x y := lintegral_withDensity_eq_lintegral_mul _ hf hm3
  have hm4 : Measurable fun x ↦ f x * ∫⁻ y, f y * e x y := hf.mul hm3
  rw [hout, ← lintegral_const_mul _ hm4]
  refine lintegral_congr fun x ↦ ?_
  have hm5 : Measurable fun y ↦ f y * e x y := hf.mul (he1 x)
  rw [← mul_assoc, ← lintegral_const_mul _ hm5]
  exact lintegral_congr fun y ↦ by ring

/-- The energy with a Gaussian weight. -/
private theorem gauss_energy (f : (ι → ℝ) → ℝ≥0∞) (hf : Measurable f) (h1 : ∫⁻ x, f x ≠ ∞) (t : ℝ)
    (ht : 0 < t) : ∫⁻ ξ, ‖ft (volume.withDensity f) ξ‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, (t * ξ i) ^ 2)) =
        ∫⁻ x, ∫⁻ y, gs t x y * (f x * f y) := by
  have : IsFiniteMeasure ((volume : Measure (ι → ℝ)).withDensity f) := isFiniteMeasure_withDensity h1
  have hm : Measurable (Function.uncurry fun x y : ι → ℝ ↦
      ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, ((x i - y i) / t) ^ 2))) := by
    unfold Function.uncurry; fun_prop
  rw [lintegral_ft_gauss _ (fun _ ↦ t) fun _ ↦ ht]
  unfold gs
  exact density_double f hf _ hm _

/-- The square of the difference of two nonnegative numbers. -/
private noncomputable def dsq (a c : ℝ≥0∞) : ℝ≥0∞ := (a - c) ^ 2 + (c - a) ^ 2

private theorem dsq_add (a c : ℝ≥0∞) (ha : a ≠ ∞) (hc : c ≠ ∞) :
    dsq a c + 2 * (a * c) = a ^ 2 + c ^ 2 := by
  lift a to ℝ≥0 using ha
  lift c to ℝ≥0 using hc
  unfold dsq
  norm_cast
  rcases le_total a c with h | h
  · obtain ⟨d, rfl⟩ := exists_add_of_le h
    rw [tsub_eq_zero_of_le h, add_tsub_cancel_left]
    ring
  · obtain ⟨d, rfl⟩ := exists_add_of_le h
    rw [tsub_eq_zero_of_le h, add_tsub_cancel_left]
    ring

private theorem dsq_min (a c L : ℝ≥0∞) : dsq (min a L) (min c L) ≤ dsq a c := by
  unfold dsq
  have h : ∀ a c : ℝ≥0∞, min a L - min c L ≤ a - c := fun a c ↦ by
    rcases le_total c L with h1 | h1
    · rw [min_eq_left h1]; exact tsub_le_tsub_right (min_le_left _ _) _
    · rw [min_eq_right h1, tsub_eq_zero_of_le (min_le_right _ _)]; exact bot_le
  exact add_le_add (pow_le_pow_left' (h a c) 2) (pow_le_pow_left' (h c a) 2)

private theorem cancel_aux {D U W S : ℝ≥0∞} (h1 : U + W = S) (h2 : S ≠ ∞)
    (h3 : D + 2 * U = S + S) : 2 * W = D := by
  have hU : U ≠ ∞ := ne_top_of_le_ne_top h2 (h1 ▸ le_self_add)
  have hW : W ≠ ∞ := ne_top_of_le_ne_top h2 (h1 ▸ le_add_self)
  have hD : D ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h2, h2⟩) (h3 ▸ le_self_add)
  subst h1
  lift U to ℝ≥0 using hU
  lift W to ℝ≥0 using hW
  lift D to ℝ≥0 using hD
  norm_cast at h3 ⊢
  refine NNReal.eq ?_
  have h4 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h3
  push_cast at h4 ⊢
  linarith

private theorem exp_sum_le_one (t : ℝ) (ξ : ι → ℝ) :
    Real.exp (-Real.pi * ∑ i, (t * ξ i) ^ 2) ≤ 1 := by
  refine Real.exp_le_one_iff.2 ?_
  have : 0 ≤ ∑ i, (t * ξ i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  nlinarith [Real.pi_pos]

private theorem energy_split (f : (ι → ℝ) → ℝ≥0∞) (hf : Measurable f) (h1 : ∫⁻ x, f x ≠ ∞) (t : ℝ) :
    (∫⁻ ξ, ‖ft (volume.withDensity f) ξ‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, (t * ξ i) ^ 2))) +
    ∫⁻ ξ, ‖ft (volume.withDensity f) ξ‖ₑ ^ 2 *
      ENNReal.ofReal (1 - Real.exp (-Real.pi * ∑ i, (t * ξ i) ^ 2)) = ∫⁻ x, f x ^ 2 := by
  have hfin : IsFiniteMeasure ((volume : Measure (ι → ℝ)).withDensity f) :=
    isFiniteMeasure_withDensity h1
  have hft : Measurable fun ξ ↦ ‖ft (volume.withDensity f) ξ‖ₑ ^ 2 :=
    (continuous_ft _).measurable.enorm.pow_const 2
  have hme : Measurable fun ξ : ι → ℝ ↦ ‖ft (volume.withDensity f) ξ‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, (t * ξ i) ^ 2)) := hft.mul (by fun_prop)
  rw [← plancherel_withDensity f hf h1, ← lintegral_add_left hme]
  refine lintegral_congr fun ξ ↦ ?_
  rw [← mul_add, ← ENNReal.ofReal_add (Real.exp_pos _).le (by linarith [exp_sum_le_one t ξ])]
  simp

private theorem measurable_gs1 (t : ℝ) (x : ι → ℝ) : Measurable fun y ↦ gs t x y :=
  (measurable_gs t).of_uncurry_left

private theorem gs_fst (f : (ι → ℝ) → ℝ≥0∞) (t : ℝ) (ht : 0 < t) :
    ∫⁻ x, ∫⁻ y, gs t x y * f x ^ 2 = ∫⁻ x, f x ^ 2 := by
  refine lintegral_congr fun x ↦ ?_
  rw [lintegral_mul_const _ (measurable_gs1 t x), lintegral_gs t ht, one_mul]

private theorem gs_snd (f : (ι → ℝ) → ℝ≥0∞) (hf : Measurable f) (t : ℝ) (ht : 0 < t) :
    ∫⁻ x, ∫⁻ y, gs t x y * f y ^ 2 = ∫⁻ x, f x ^ 2 := by
  have hm4 : Measurable fun p : (ι → ℝ) × (ι → ℝ) ↦ gs t p.1 p.2 * f p.2 ^ 2 :=
    (measurable_gs t).mul ((hf.comp measurable_snd).pow_const 2)
  rw [lintegral_lintegral_swap (f := fun x y ↦ gs t x y * f y ^ 2) hm4.aemeasurable,
    ← gs_fst f t ht]
  exact lintegral_congr fun y ↦ lintegral_congr fun x ↦ by rw [gs_symm]

/-- A double integral of a sum. -/
private theorem double_add (F G : (ι → ℝ) → (ι → ℝ) → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x, ∫⁻ y, F x y) + ∫⁻ x, ∫⁻ y, G x y = ∫⁻ x, ∫⁻ y, (F x y + G x y) := by
  have h1 : Measurable fun x ↦ ∫⁻ y, F x y := hF.lintegral_prod_right'
  rw [← lintegral_add_left h1]
  refine lintegral_congr fun x ↦ ?_
  rw [← lintegral_add_left (show Measurable (F x) from hF.of_uncurry_left)]

private theorem energy_sum (f : (ι → ℝ) → ℝ≥0∞) (hf : Measurable f) (h1 : ∫⁻ x, f x ≠ ∞) (t : ℝ)
    (ht : 0 < t) : (∫⁻ x, ∫⁻ y, gs t x y * dsq (f x) (f y)) +
      2 * ∫⁻ x, ∫⁻ y, gs t x y * (f x * f y) = (∫⁻ x, f x ^ 2) + ∫⁻ x, f x ^ 2 := by
  have hfae : ∀ᵐ x, f x ≠ ∞ := (ae_lt_top hf h1).mono fun x hx ↦ hx.ne
  have h3 : Measurable fun p : (ι → ℝ) × (ι → ℝ) ↦ f p.1 := hf.comp measurable_fst
  have h4 : Measurable fun p : (ι → ℝ) × (ι → ℝ) ↦ f p.2 := hf.comp measurable_snd
  have hdm : Measurable (Function.uncurry fun x y ↦ gs t x y * dsq (f x) (f y)) :=
    (measurable_gs t).mul (((h3.sub h4).pow_const 2).add ((h4.sub h3).pow_const 2))
  have hm6 : Measurable (Function.uncurry fun x y ↦ gs t x y * f x ^ 2) :=
    (measurable_gs t).mul (h3.pow_const 2)
  have e0 : 2 * ∫⁻ x, ∫⁻ y, gs t x y * (f x * f y) =
      ∫⁻ x, ∫⁻ y, 2 * (gs t x y * (f x * f y)) := by
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    exact lintegral_congr fun x ↦ (lintegral_const_mul' _ _ (by norm_num)).symm
  have e1 : (∫⁻ x, f x ^ 2) + ∫⁻ x, f x ^ 2 =
      ∫⁻ x, ∫⁻ y, (gs t x y * f x ^ 2 + gs t x y * f y ^ 2) := by
    rw [← double_add _ _ hm6, gs_fst f t ht, gs_snd f hf t ht]
  rw [e0, e1, double_add _ _ hdm]
  refine lintegral_congr_ae (hfae.mono fun x hx ↦ ?_)
  refine lintegral_congr_ae (hfae.mono fun y hy ↦ ?_)
  simp only
  rw [← mul_add, ← dsq_add _ _ hx hy]
  ring

/-- The energy that the Gaussian removes is a double integral of squares of differences. -/
private theorem energy_identity (f : (ι → ℝ) → ℝ≥0∞) (hf : Measurable f) (h1 : ∫⁻ x, f x ≠ ∞)
    (h2 : ∫⁻ x, f x ^ 2 ≠ ∞) (t : ℝ) (ht : 0 < t) :
    2 * ∫⁻ ξ, ‖ft (volume.withDensity f) ξ‖ₑ ^ 2 *
      ENNReal.ofReal (1 - Real.exp (-Real.pi * ∑ i, (t * ξ i) ^ 2)) =
        ∫⁻ x, ∫⁻ y, gs t x y * dsq (f x) (f y) := by
  have h3 := energy_sum f hf h1 t ht
  rw [← gauss_energy f hf h1 t ht] at h3
  exact cancel_aux (energy_split f hf h1 t) h2 h3

/-- A truncation loses no more energy to a Gaussian than the function. -/
private theorem trunc_scale (g : (ι → ℝ) → ℝ≥0∞) (hg : Measurable g) (h1 : ∫⁻ x, g x ≠ ∞)
    (h2 : ∫⁻ x, g x ^ 2 ≠ ∞) (L : ℝ≥0∞) (t : ℝ) (ht : 0 < t) :
    ∫⁻ ξ, ‖ft (volume.withDensity fun w ↦ min (g w) L) ξ‖ₑ ^ 2 *
      ENNReal.ofReal (1 - Real.exp (-Real.pi * ∑ i, (t * ξ i) ^ 2)) ≤
    ∫⁻ ξ, ‖ft (volume.withDensity g) ξ‖ₑ ^ 2 *
      ENNReal.ofReal (1 - Real.exp (-Real.pi * ∑ i, (t * ξ i) ^ 2)) := by
  have hm : Measurable fun w ↦ min (g w) L := hg.min measurable_const
  have h1' : ∫⁻ x, min (g x) L ≠ ∞ :=
    ne_top_of_le_ne_top h1 (lintegral_mono fun x ↦ min_le_left _ _)
  have h2' : ∫⁻ x, (min (g x) L) ^ 2 ≠ ∞ :=
    ne_top_of_le_ne_top h2 (lintegral_mono fun x ↦ pow_le_pow_left' (min_le_left _ _) 2)
  refine (ENNReal.mul_le_mul_iff_right (a := 2) two_ne_zero (by norm_num)).1 ?_
  rw [energy_identity g hg h1 h2 t ht, energy_identity _ hm h1' h2' t ht]
  exact lintegral_mono fun x ↦ lintegral_mono fun y ↦ mul_le_mul_right (dsq_min _ _ _) _

/-- The weight of the scale `2⁻ⁱ`. -/
private noncomputable def wt (β : ℝ) (i : ℕ) (ξ : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((2 : ℝ) ^ β) ^ i) *
    ENNReal.ofReal (1 - Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ i * ξ j) ^ 2))

private theorem weight_lower (β : ℝ) (hβ : 0 < β) : ∃ C : ℝ, 0 < C ∧ ∀ ξ : ι → ℝ,
    ENNReal.ofReal ((1 + ‖ξ‖) ^ β) ≤ ENNReal.ofReal C * (1 + ∑' i, wt β i ξ) := by
  have he : 0 < 1 - Real.exp (-Real.pi) := by
    have : Real.exp (-Real.pi) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith [Real.pi_pos])
    rw [Real.exp_zero] at this; linarith
  set c := (1 - Real.exp (-Real.pi))⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 he
  have h4p : (0 : ℝ) < 4 ^ β := by positivity
  refine ⟨4 ^ β * (1 + c), by positivity, fun ξ ↦ ?_⟩
  rcases le_total ‖ξ‖ 1 with h | h
  · calc ENNReal.ofReal ((1 + ‖ξ‖) ^ β) ≤ ENNReal.ofReal (4 ^ β * (1 + c)) * 1 := by
          rw [mul_one]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (1 + ‖ξ‖) ^ β ≤ 4 ^ β :=
                Real.rpow_le_rpow (by positivity) (by linarith) hβ.le
            _ ≤ _ := le_mul_of_one_le_right h4p.le (by linarith)
      _ ≤ _ := by gcongr; exact le_self_add
  · obtain ⟨i, h1, h2⟩ := exists_nat_pow_near h one_lt_two
    calc ENNReal.ofReal ((1 + ‖ξ‖) ^ β) ≤ ENNReal.ofReal (4 ^ β * (1 + c)) * wt β i ξ := by
          rw [wt, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h3 : 1 ≤ ∑ j, ((2 : ℝ)⁻¹ ^ i * ξ j) ^ 2 := by
            have h5 := norm_sq_le_nsq ((2 : ℝ)⁻¹ ^ i • ξ)
            have h6 : 1 ≤ ‖(2 : ℝ)⁻¹ ^ i • ξ‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_pow, ← div_eq_inv_mul]
              exact (one_le_div (by positivity)).2 h1
            calc (1 : ℝ) = 1 ^ 2 := (one_pow 2).symm
              _ ≤ ‖(2 : ℝ)⁻¹ ^ i • ξ‖ ^ 2 := by gcongr
              _ ≤ _ := h5
          have h7 : 1 - Real.exp (-Real.pi) ≤
              1 - Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ i * ξ j) ^ 2) := by
            have : Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ i * ξ j) ^ 2) ≤ Real.exp (-Real.pi) :=
              Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
            linarith
          calc (1 + ‖ξ‖) ^ β ≤ (4 * 2 ^ i) ^ β := by
                refine Real.rpow_le_rpow (by positivity) ?_ hβ.le
                rw [pow_succ] at h2; linarith
            _ = 4 ^ β * (c * (((2 : ℝ) ^ β) ^ i * (1 - Real.exp (-Real.pi)))) := by
                rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_pow_comm two_pos.le, hc]
                field_simp
            _ ≤ 4 ^ β * ((1 + c) * (((2 : ℝ) ^ β) ^ i *
                  (1 - Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ i * ξ j) ^ 2)))) := by
                gcongr; linarith
            _ = _ := by ring
      _ ≤ _ := by 
          refine mul_le_mul_right ?_ _
          exact (ENNReal.le_tsum (f := fun i ↦ wt β i ξ) i).trans le_add_self

/-- A sum with a growing and a decreasing geometric bound. -/
private theorem two_sided_sum (w : ℕ → ℝ≥0∞) (β y c : ℝ) (hβ : 0 < β) (hβ2 : β < 2) (hy : 1 ≤ y)
    (hc : 0 ≤ c) (h1 : ∀ i, w i ≤ ENNReal.ofReal (((2 : ℝ) ^ β) ^ i))
    (h2 : ∀ i, w i ≤ ENNReal.ofReal (c * y ^ 2 * ((2 : ℝ) ^ β / 4) ^ i)) :
    ∑' i, w i ≤ ENNReal.ofReal (((2 : ℝ) ^ β / (2 ^ β - 1) +
      c * (1 - (2 : ℝ) ^ β / 4)⁻¹ * 2 ^ β) * y ^ β) := by
  set q : ℝ := 2 ^ β with hq
  have hq1 : 1 < q := Real.one_lt_rpow one_lt_two hβ
  have hq0 : 0 < q := by linarith
  set r : ℝ := q / 4 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by
    have : q < 2 ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hβ2
    rw [hr, div_lt_one (by norm_num)]
    calc q < 2 ^ (2 : ℝ) := this
      _ = 4 := by norm_num
  have hy0 : 0 < y := by linarith
  have hqq : 0 < q / (q - 1) := div_pos hq0 (by linarith)
  have hrr : 0 < (1 - r)⁻¹ := inv_pos.2 (by linarith)
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hy one_lt_two
  have h3 : q ^ n ≤ y ^ β := by
    rw [hq, Real.rpow_pow_comm two_pos.le]
    exact Real.rpow_le_rpow (by positivity) hn1 hβ.le
  have hhead : ∑ i ∈ Finset.range (n + 1), w i ≤ ENNReal.ofReal (q / (q - 1) * y ^ β) := by
    calc ∑ i ∈ Finset.range (n + 1), w i
        ≤ ∑ i ∈ Finset.range (n + 1), ENNReal.ofReal (q ^ i) := Finset.sum_le_sum fun i _ ↦ h1 i
      _ = ENNReal.ofReal (∑ i ∈ Finset.range (n + 1), q ^ i) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [geom_sum_eq hq1.ne', div_mul_eq_mul_div]
          refine div_le_div_of_nonneg_right ?_ (by linarith)
          calc q ^ (n + 1) - 1 ≤ q * q ^ n := by rw [pow_succ]; linarith
            _ ≤ _ := by gcongr
  have htail : ∑' i, w (i + (n + 1)) ≤ ENNReal.ofReal (c * (1 - r)⁻¹ * q * y ^ β) := by
    calc ∑' i, w (i + (n + 1)) ≤ ∑' i, ENNReal.ofReal (c * y ^ 2 * r ^ (n + 1) * r ^ i) :=
          ENNReal.tsum_le_tsum fun i ↦ (h2 _).trans (le_of_eq (by rw [pow_add]; congr 1; ring))
      _ = ENNReal.ofReal (c * y ^ 2 * r ^ (n + 1) * (1 - r)⁻¹) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity)
            ((summable_geometric_of_lt_one hr0.le hr1).mul_left _), tsum_mul_left,
            tsum_geometric_of_lt_one hr0.le hr1]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h4 : y ^ 2 * r ^ (n + 1) ≤ q * y ^ β := by
            have h5 : y ^ 2 ≤ 4 ^ (n + 1) := by
              calc y ^ 2 ≤ ((2 : ℝ) ^ (n + 1)) ^ 2 := by gcongr
                _ = 4 ^ (n + 1) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
            calc y ^ 2 * r ^ (n + 1) ≤ 4 ^ (n + 1) * r ^ (n + 1) := by gcongr
              _ = q ^ (n + 1) := by rw [← mul_pow, hr]; congr 1; ring
              _ = q * q ^ n := pow_succ' _ _
              _ ≤ _ := by gcongr
          calc c * y ^ 2 * r ^ (n + 1) * (1 - r)⁻¹ = c * (1 - r)⁻¹ * (y ^ 2 * r ^ (n + 1)) := by ring
            _ ≤ c * (1 - r)⁻¹ * (q * y ^ β) := by gcongr
            _ = _ := by ring
  have hs : ∑' i, w i = ∑ i ∈ Finset.range (n + 1), w i + ∑' i, w (i + (n + 1)) :=
    (ENNReal.summable.sum_add_tsum_nat_add').symm
  rw [hs, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add hhead htail

private theorem wt_le_one (β : ℝ) (i : ℕ) (ξ : ι → ℝ) :
    wt β i ξ ≤ ENNReal.ofReal (((2 : ℝ) ^ β) ^ i) := by
  have h : ENNReal.ofReal (1 - Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ i * ξ j) ^ 2)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (by linarith [Real.exp_pos (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ i * ξ j) ^ 2)])
  exact (mul_le_mul_right h _).trans (mul_one _).le

private theorem wt_le_sq (β : ℝ) (i : ℕ) (ξ : ι → ℝ) :
    wt β i ξ ≤ ENNReal.ofReal (Real.pi * dm ι * (1 + ‖ξ‖) ^ 2 * ((2 : ℝ) ^ β / 4) ^ i) := by
  unfold wt
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set y : ℝ := 1 + ‖ξ‖ with hy
  have h1 : 1 - Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ i * ξ j) ^ 2) ≤
      Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ i * ξ j) ^ 2 := by
    have := Real.add_one_le_exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ i * ξ j) ^ 2); linarith
  have h2 : ∑ j, ((2 : ℝ)⁻¹ ^ i * ξ j) ^ 2 ≤ dm ι * (((4 : ℝ)⁻¹) ^ i * y ^ 2) := by
    have h3 : ∑ j, ((2 : ℝ)⁻¹ ^ i * ξ j) ^ 2 = ((4 : ℝ)⁻¹) ^ i * nsq ξ := by
      rw [nsq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul]; norm_num
    have h4 : ‖ξ‖ ≤ y := by rw [hy]; linarith
    rw [h3]
    calc ((4 : ℝ)⁻¹) ^ i * nsq ξ ≤ ((4 : ℝ)⁻¹) ^ i * (dm ι * ‖ξ‖ ^ 2) := by
          gcongr; exact nsq_le ξ
      _ ≤ ((4 : ℝ)⁻¹) ^ i * (dm ι * y ^ 2) := by gcongr
      _ = _ := by ring
  calc ((2 : ℝ) ^ β) ^ i * (1 - Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ i * ξ j) ^ 2))
      ≤ ((2 : ℝ) ^ β) ^ i * (Real.pi * (dm ι * (((4 : ℝ)⁻¹) ^ i * y ^ 2))) := by
        gcongr; exact h1.trans (by gcongr)
    _ = _ := by rw [div_eq_mul_inv, mul_pow]; ring

private theorem weight_upper (β : ℝ) (hβ : 0 < β) (hβ2 : β < 2) : ∃ C : ℝ, 0 < C ∧ ∀ ξ : ι → ℝ,
    1 + ∑' i, wt β i ξ ≤ ENNReal.ofReal C * ENNReal.ofReal ((1 + ‖ξ‖) ^ β) := by
  set K : ℝ := (2 : ℝ) ^ β / (2 ^ β - 1) +
    Real.pi * dm ι * (1 - (2 : ℝ) ^ β / 4)⁻¹ * 2 ^ β with hK
  refine ⟨1 + |K|, by positivity, fun ξ ↦ ?_⟩
  have hy1 : 1 ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h1 := two_sided_sum (fun i ↦ wt β i ξ) β (1 + ‖ξ‖) (Real.pi * dm ι) hβ hβ2 hy1
    (by positivity) (fun i ↦ wt_le_one β i ξ) (fun i ↦ wt_le_sq β i ξ)
  have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 * (1 + ‖ξ‖) ^ β) := by
    rw [one_mul, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hy1 hβ.le)
  have h3 : ENNReal.ofReal (K * (1 + ‖ξ‖) ^ β) ≤ ENNReal.ofReal (|K| * (1 + ‖ξ‖) ^ β) :=
    ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self K)
  refine (add_le_add h2 (h1.trans h3)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

theorem trunc_le (β : ℝ) (hβ : 0 < β) (hβ2 : β < 2) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ g : (ι → ℝ) → ℝ≥0∞, Measurable g → ∫⁻ x, g x ≠ ∞ → ∀ Λ : ℝ≥0∞,
      ∫⁻ ξ, ‖ft (volume.withDensity fun w ↦ min (g w) Λ) ξ‖ₑ ^ 2 *
          ENNReal.ofReal ((1 + ‖ξ‖) ^ β) ≤
        ENNReal.ofReal C₃ * ∫⁻ ξ, ‖ft (volume.withDensity g) ξ‖ₑ ^ 2 *
          ENNReal.ofReal ((1 + ‖ξ‖) ^ β) := by
  obtain ⟨C₁, hC₁, h1⟩ := weight_lower (ι := ι) β hβ
  obtain ⟨C₂, hC₂, h2⟩ := weight_upper (ι := ι) β hβ hβ2
  refine ⟨C₁ * C₂, by positivity, fun g hg hg1 L ↦ ?_⟩
  set F : (ι → ℝ) → ℝ≥0∞ := fun ξ ↦ ‖ft (volume.withDensity g) ξ‖ₑ ^ 2 with hF
  set F' : (ι → ℝ) → ℝ≥0∞ := fun ξ ↦ ‖ft (volume.withDensity fun w ↦ min (g w) L) ξ‖ₑ ^ 2 with hF'
  rcases eq_or_ne (∫⁻ ξ, F ξ * ENNReal.ofReal ((1 + ‖ξ‖) ^ β)) ∞ with htop | hfin
  · rw [show (∫⁻ ξ, ‖ft (volume.withDensity g) ξ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ξ‖) ^ β)) = ∞ from
      htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hm : Measurable fun w ↦ min (g w) L := hg.min measurable_const
  have hg1' : ∫⁻ x, min (g x) L ≠ ∞ :=
    ne_top_of_le_ne_top hg1 (lintegral_mono fun x ↦ min_le_left _ _)
  have hfm : IsFiniteMeasure ((volume : Measure (ι → ℝ)).withDensity g) :=
    isFiniteMeasure_withDensity hg1
  have hfm' : IsFiniteMeasure ((volume : Measure (ι → ℝ)).withDensity fun w ↦ min (g w) L) :=
    isFiniteMeasure_withDensity hg1'
  have hFm : Measurable F := (continuous_ft _).measurable.enorm.pow_const 2
  have hFm' : Measurable F' := (continuous_ft _).measurable.enorm.pow_const 2
  have hp1 : ∫⁻ ξ, F ξ = ∫⁻ x, g x ^ 2 := plancherel_withDensity g hg hg1
  have hp2 : ∫⁻ ξ, F' ξ = ∫⁻ x, (min (g x) L) ^ 2 := plancherel_withDensity _ hm hg1'
  have hg2 : ∫⁻ x, g x ^ 2 ≠ ∞ := by
    rw [← hp1]
    refine ne_top_of_le_ne_top hfin (lintegral_mono fun ξ ↦ ?_)
    calc F ξ = F ξ * 1 := (mul_one _).symm
      _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal
          (Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg _)) hβ.le)
  have hwm : ∀ i, Measurable (wt β i : (ι → ℝ) → ℝ≥0∞) := fun i ↦ by unfold wt; fun_prop
  have hexpand : ∀ G : (ι → ℝ) → ℝ≥0∞, Measurable G →
      ∫⁻ ξ, G ξ * (1 + ∑' i, wt β i ξ) = (∫⁻ ξ, G ξ) + ∑' i : ℕ, ENNReal.ofReal (((2 : ℝ) ^ β) ^ i) *
        ∫⁻ ξ, G ξ * ENNReal.ofReal
          (1 - Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ i * ξ j) ^ 2)) := by
    intro G hG
    simp only [mul_add, mul_one]
    rw [lintegral_add_left hG]
    congr 1
    simp only [← ENNReal.tsum_mul_left]
    have h4 : ∀ i, AEMeasurable fun ξ ↦ G ξ * wt β i ξ := fun i ↦ (hG.mul (hwm i)).aemeasurable
    rw [lintegral_tsum h4]
    refine tsum_congr fun i ↦ ?_
    have h3 : Measurable fun ξ : ι → ℝ ↦ G ξ * ENNReal.ofReal
        (1 - Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ i * ξ j) ^ 2)) := hG.mul (by fun_prop)
    rw [← lintegral_const_mul _ h3]
    refine lintegral_congr fun ξ ↦ ?_
    unfold wt; ring
  have hcomp : ∫⁻ ξ, F' ξ * (1 + ∑' i, wt β i ξ) ≤ ∫⁻ ξ, F ξ * (1 + ∑' i, wt β i ξ) := by
    rw [hexpand F hFm, hexpand F' hFm', hp1, hp2]
    refine add_le_add (lintegral_mono fun x ↦ pow_le_pow_left' (min_le_left _ _) 2)
      (ENNReal.tsum_le_tsum fun i ↦ mul_le_mul_right ?_ _)
    exact trunc_scale g hg hg1 hg2 L _ (by positivity)
  have hpm : Measurable fun ξ : ι → ℝ ↦ ENNReal.ofReal ((1 + ‖ξ‖) ^ β) := by
    have : Measurable fun ξ : ι → ℝ ↦ (1 + ‖ξ‖) ^ β := by fun_prop
    exact this.ennreal_ofReal
  calc ∫⁻ ξ, F' ξ * ENNReal.ofReal ((1 + ‖ξ‖) ^ β)
      ≤ ∫⁻ ξ, ENNReal.ofReal C₁ * (F' ξ * (1 + ∑' i, wt β i ξ)) := by
        refine lintegral_mono fun ξ ↦ (mul_le_mul_right (h1 ξ) _).trans (le_of_eq (by ring))
    _ = ENNReal.ofReal C₁ * ∫⁻ ξ, F' ξ * (1 + ∑' i, wt β i ξ) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C₁ * ∫⁻ ξ, F ξ * (1 + ∑' i, wt β i ξ) := by gcongr
    _ ≤ ENNReal.ofReal C₁ * ∫⁻ ξ, ENNReal.ofReal C₂ * (F ξ * ENNReal.ofReal ((1 + ‖ξ‖) ^ β)) := by
        refine mul_le_mul_right (lintegral_mono fun ξ ↦ ?_) _
        exact (mul_le_mul_right (h2 ξ) _).trans (le_of_eq (by ring))
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul hC₁.le]

end NullSec
