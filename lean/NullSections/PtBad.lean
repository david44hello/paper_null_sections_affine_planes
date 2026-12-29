-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.PtMollify

/-!
# Few bad matrices

A measure with a ball bound gives little mass to the matrices with a large average.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

private theorem norm_up_sub (X X' : M → I → ℝ) (v : I → ℝ) (hv : ‖v‖ ≤ 1) (a : ℝ) (ha : 0 < a) :
    ‖up X (a • v) - up X' (a • v)‖ ≤ a * (dm I * ‖X - X'‖) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  cases i with
  | inl i => simp only [up, Pi.sub_apply, Sum.elim_inl, sub_self, norm_zero]; positivity
  | inr c =>
    simp only [up, Pi.sub_apply, Sum.elim_inr, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have h : ∀ i ∈ Finset.univ, ‖X c i * (a • v) i - X' c i * (a • v) i‖ ≤ a * ‖X - X'‖ :=
      fun i _ ↦ by
        rw [← sub_mul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Real.norm_of_nonneg ha.le]
        have h1 : ‖X c i - X' c i‖ ≤ ‖X - X'‖ :=
          (norm_le_pi_norm ((X - X') c) i).trans (norm_le_pi_norm (X - X') c)
        have h2 : ‖v i‖ ≤ 1 := (norm_le_pi_norm v i).trans hv
        calc ‖X c i - X' c i‖ * (a * ‖v i‖) ≤ ‖X - X'‖ * (a * 1) := by gcongr
          _ = _ := by ring
    calc _ ≤ Finset.univ.card • (a * ‖X - X'‖) := Finset.sum_le_card_nsmul Finset.univ _ _ h
      _ = _ := by rw [nsmul_eq_mul, Finset.card_univ]; simp only [dm]; ring

private theorem continuous_up_smul (X : M → I → ℝ) (a : ℝ) :
    Continuous fun v : I → ℝ ↦ up X (a • v) := by
  refine continuous_pi fun i ↦ ?_
  cases i <;> simp only [up, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] <;> fun_prop

/-- The average is Lipschitz in the matrix. -/
private theorem avg_lip {χ : (I → ℝ) → ℝ} (hχ : IsBump χ) {f : (I ⊕ M → ℝ) → ℂ} {Lf a : ℝ}
    (hf : Continuous f) (hL : 0 ≤ Lf) (hLf : ∀ y y', ‖f y - f y'‖ ≤ Lf * ‖y - y'‖) (ha : 0 < a)
    (X X' : M → I → ℝ) (y : I ⊕ M → ℝ) :
    ‖planeAvg χ a X f y - planeAvg χ a X' f y‖ ≤ Lf * (a * (dm I * ‖X - X'‖)) := by
  have hcs : HasCompactSupport χ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : I → ℝ) 1) fun v hv ↦ hχ.2.2.1 v hv
  have hint : ∀ X : M → I → ℝ, Integrable fun v ↦ (χ v : ℂ) * f (y + up X (a • v)) := fun X ↦ by
    have hc : Continuous fun v ↦ (χ v : ℂ) * f (y + up X (a • v)) :=
      (Complex.continuous_ofReal.comp hχ.1.continuous).mul
        (hf.comp (continuous_const.add (continuous_up_smul X a)))
    refine hc.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : I → ℝ) 1) fun v hv ↦ ?_
    rw [hχ.2.2.1 v hv]
    simp
  have hχi : Integrable χ := hχ.1.continuous.integrable_of_hasCompactSupport hcs
  unfold planeAvg
  rw [← integral_sub (hint X) (hint X')]
  calc _ ≤ ∫ v, χ v * (Lf * (a * (dm I * ‖X - X'‖))) := by
        refine norm_integral_le_of_norm_le (hχi.mul_const _) (ae_of_all _ fun v ↦ ?_)
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ.2.1 v)]
        by_cases hv : v ∈ closedBall (0 : I → ℝ) 1
        · refine mul_le_mul_of_nonneg_left ((hLf _ _).trans ?_) (hχ.2.1 v)
          rw [add_sub_add_left_eq_sub]
          gcongr
          exact norm_up_sub X X' v (mem_closedBall_zero_iff.1 hv) a ha
        · rw [hχ.2.2.1 v hv, zero_mul, zero_mul]
    _ = _ := by rw [integral_mul_const, hχ.2.2.2, one_mul]

theorem bad_le (b θ : ℝ) (hb : 0 < b) (h0 : 0 ≤ θ) {χ : (I → ℝ) → ℝ} (hχ : IsBump χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ) (ω' : Measure (M → I → ℝ)), 0 ≤ N → IsFiniteMeasure ω' →
      ω' (closedBall 0 b)ᶜ = 0 → Growth ω' (dm M * dm I - θ) N →
      ∀ (f : (I ⊕ M → ℝ) → ℂ) (Lf τ a : ℝ), Continuous f → 0 ≤ Lf →
        (∀ y y', ‖f y - f y'‖ ≤ Lf * ‖y - y'‖) → 0 < τ → 0 < a → a ≤ 1 → ∀ y,
        ω' {X | τ < ‖planeAvg χ a X f y‖} ≤
          ENNReal.ofReal (C * N * (max 1 (Lf * a / τ)) ^ θ * τ ^ (-(2 : ℝ))) *
            ∫⁻ X in closedBall (0 : M → I → ℝ) (b + 1), ‖planeAvg χ a X f y‖ₑ ^ 2 := by
  refine ⟨4 * (2 * (dm I + 1)) ^ θ, by positivity,
    fun N ω' hN hfin hω hg f Lf τ a hf hL hLf hτ ha _ y ↦ ?_⟩
  set P : (M → I → ℝ) → ℂ := fun X ↦ planeAvg χ a X f y with hP
  have hlip : ∀ X X', ‖P X - P X'‖ ≤ Lf * (a * (dm I * ‖X - X'‖)) := fun X X' ↦
    avg_lip hχ hf hL hLf ha X X' y
  have hPc : Continuous P := by
    have h1 : LipschitzWith (Real.toNNReal (Lf * (a * dm I))) P :=
      LipschitzWith.of_dist_le_mul fun X X' ↦ by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
        exact (hlip X X').trans (le_of_eq (by ring))
    exact h1.continuous
  set q : ℝ := max 1 (Lf * a / τ) with hq
  have hq1 : 1 ≤ q := le_max_left _ _
  have hq0 : 0 < q := by linarith
  have hqL : Lf * a ≤ q * τ := (div_le_iff₀ hτ).1 (le_max_right _ _)
  set u : ℝ := (2 * (dm I + 1) * q)⁻¹ with hu
  have hd : 0 ≤ dm I := Nat.cast_nonneg _
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hnear : ∀ X X', ‖X - X'‖ ≤ u → ‖P X - P X'‖ ≤ τ / 2 := by
    intro X X' h
    calc ‖P X - P X'‖ ≤ Lf * (a * (dm I * ‖X - X'‖)) := hlip X X'
      _ ≤ Lf * (a * (dm I * u)) := by gcongr
      _ = Lf * a * (dm I * u) := by ring
      _ ≤ q * τ * ((dm I + 1) * u) := by gcongr; linarith
      _ = τ / 2 := by rw [hu]; field_simp
  let S : Set (M → I → ℝ) := {X | τ < ‖P X‖} ∩ closedBall 0 b
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const hPc.norm.measurable).inter measurableSet_closedBall
  have hS : ω' {X | τ < ‖P X‖} ≤ ω' S := by
    have h1 : {X | τ < ‖P X‖} ⊆ S ∪ (closedBall 0 b)ᶜ := by
      intro X hX
      by_cases h : X ∈ closedBall (0 : M → I → ℝ) b
      · exact Or.inl ⟨hX, h⟩
      · exact Or.inr h
    calc _ ≤ ω' S + ω' (closedBall 0 b)ᶜ := (measure_mono h1).trans (measure_union_le _ _)
      _ = ω' S := by rw [hω, add_zero]
  have hpt : ∀ X', ω' (S ∩ closedBall X' u) ≤
      ENNReal.ofReal (N * u ^ (dm M * dm I - θ) * (4 * τ ^ (-(2 : ℝ)))) *
        (closedBall 0 (b + 1)).indicator (fun X' ↦ ‖P X'‖ₑ ^ 2) X' := by
    intro X'
    rcases (S ∩ closedBall X' u).eq_empty_or_nonempty with h | ⟨X, ⟨hX1, hX2⟩, hX3⟩
    · rw [h, measure_empty]; exact bot_le
    · rw [mem_closedBall, dist_eq_norm] at hX3
      rw [mem_closedBall_zero_iff] at hX2
      have h1 : X' ∈ closedBall (0 : M → I → ℝ) (b + 1) := by
        rw [mem_closedBall_zero_iff]
        calc ‖X'‖ = ‖X - (X - X')‖ := by rw [sub_sub_cancel]
          _ ≤ ‖X‖ + ‖X - X'‖ := norm_sub_le _ _
          _ ≤ b + 1 := add_le_add hX2 (hX3.trans hu1)
      have h2 : τ / 2 ≤ ‖P X'‖ := by
        have h3 : ‖P X‖ ≤ ‖P X'‖ + ‖P X - P X'‖ := norm_le_norm_add_norm_sub' _ _
        have h4 : τ < ‖P X‖ := hX1
        linarith [hnear X X' hX3]
      have h5 : 1 ≤ 4 * τ ^ (-(2 : ℝ)) * ‖P X'‖ ^ 2 := by
        have h6 : τ ^ (-(2 : ℝ)) = (τ ^ 2)⁻¹ := by
          rw [Real.rpow_neg hτ.le]; norm_cast
        have h7 : (τ / 2) ^ 2 ≤ ‖P X'‖ ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
        rw [h6, mul_assoc, ← div_eq_inv_mul, ← mul_div_assoc, le_div_iff₀ (by positivity)]
        linarith
      rw [indicator_of_mem h1, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      refine (measure_mono inter_subset_right).trans ((hg X' u hu0 hu1).trans
        (ENNReal.ofReal_le_ofReal ?_))
      calc N * u ^ (dm M * dm I - θ) = N * u ^ (dm M * dm I - θ) * 1 := (mul_one _).symm
        _ ≤ N * u ^ (dm M * dm I - θ) * (4 * τ ^ (-(2 : ℝ)) * ‖P X'‖ ^ 2) := by gcongr
        _ = _ := by ring
  set n : ℕ := Fintype.card M * Fintype.card I with hn
  set J : ℝ≥0∞ := ∫⁻ X in closedBall (0 : M → I → ℝ) (b + 1), ‖P X‖ₑ ^ 2 with hJ
  have hPm : Measurable fun X' ↦ ‖P X'‖ₑ ^ 2 := hPc.measurable.enorm.pow_const 2
  have hmain : ENNReal.ofReal ((2 * u) ^ n) * ω' S ≤
      ENNReal.ofReal (N * u ^ (dm M * dm I - θ) * (4 * τ ^ (-(2 : ℝ)))) * J := by
    rw [ball_average ω' hSm hu0.le]
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    rw [lintegral_const_mul _ (hPm.indicator measurableSet_closedBall),
      lintegral_indicator measurableSet_closedBall]
  have hp : 0 < (2 * u) ^ n := by positivity
  refine hS.trans ?_
  have h5 : ω' S ≤ ENNReal.ofReal (((2 * u) ^ n)⁻¹ *
      (N * u ^ (dm M * dm I - θ) * (4 * τ ^ (-(2 : ℝ))))) * J := by
    rw [ENNReal.ofReal_mul (p := ((2 * u) ^ n)⁻¹) (by positivity), ENNReal.ofReal_inv_of_pos hp,
      mul_assoc, mul_comm (_)⁻¹, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 hp).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm (ω' S)]
    exact hmain
  refine h5.trans ?_
  gcongr ENNReal.ofReal ?_ * _
  have h6 : u ^ (dm M * dm I - θ) = u ^ n * u ^ (-θ) := by
    rw [sub_eq_add_neg, Real.rpow_add hu0, ← Real.rpow_natCast, hn]
    push_cast; rfl
  have h7 : u ^ (-θ) = (2 * (dm I + 1)) ^ θ * q ^ θ := by
    rw [hu, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
      Real.mul_rpow (by positivity) hq0.le]
  have h9 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have h10 : ((2 * u) ^ n)⁻¹ * (N * u ^ (dm M * dm I - θ) * (4 * τ ^ (-(2 : ℝ)))) =
      ((2 : ℝ) ^ n)⁻¹ * (4 * (2 * (dm I + 1)) ^ θ * N * q ^ θ * τ ^ (-(2 : ℝ))) := by
    rw [h6, h7, mul_pow]
    have : u ^ n ≠ 0 := by positivity
    field_simp
  rw [h10]
  calc _ ≤ 1 * (4 * (2 * (dm I + 1)) ^ θ * N * q ^ θ * τ ^ (-(2 : ℝ))) := by
        gcongr; exact inv_le_one_of_one_le₀ h9
    _ = _ := one_mul _

end NullSec
