-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Tools

/-!
# Strips of matrices

A measure on matrices with a ball bound gives little mass to the matrices that send a fixed vector to a small ball.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

private theorem norm_dot_le (D : ι → L → ℝ) (ξ : ι → ℝ) :
    ‖fun l ↦ ∑ i, D i l * ξ i‖ ≤ dm ι * (‖D‖ * ‖ξ‖) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ (norm_sum_le _ _).trans ?_
  have h : ∀ i ∈ Finset.univ, ‖D i l * ξ i‖ ≤ ‖D‖ * ‖ξ‖ := fun i _ ↦ by
    rw [norm_mul]
    exact mul_le_mul ((norm_le_pi_norm (D i) l).trans (norm_le_pi_norm D i))
      (norm_le_pi_norm ξ i) (norm_nonneg _) (norm_nonneg _)
  simpa [dm] using Finset.sum_le_card_nsmul Finset.univ _ _ h

private theorem continuous_dot (ξ : ι → ℝ) :
    Continuous fun D : ι → L → ℝ ↦ fun l ↦ ∑ i, D i l * ξ i := by fun_prop

/-- For a fixed frequency the matrix is integrated through its product with the frequency. -/
theorem lintegral_dot_le (b : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ι → ℝ, ξ ≠ 0 → ∀ Ψ : (L → ℝ) → ℝ≥0∞, Measurable Ψ →
      ∫⁻ D in closedBall (0 : ι → L → ℝ) b, Ψ (fun l ↦ ∑ i, D i l * ξ i) ≤
        ENNReal.ofReal (C * ‖ξ‖ ^ (-dm L)) * ∫⁻ y in closedBall 0 (C * ‖ξ‖), Ψ y := by
  classical
  set V : ℝ≥0∞ := volume (closedBall (0 : ι → L → ℝ) (b + 1)) with hV
  have hVfin : V ≠ ∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  set C : ℝ := V.toReal + (dm ι * (b + 1) + 1) with hC
  have hC1 : dm ι * (b + 1) + 1 ≤ C := by linarith [ENNReal.toReal_nonneg (a := V)]
  have hCV : V.toReal ≤ C := by
    have : 0 ≤ dm ι * (b + 1) + 1 := by positivity
    linarith
  refine ⟨C, by positivity, fun ξ hξ Ψ hΨ ↦ ?_⟩
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hξ (Subsingleton.elim _ _)
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i ↦ ‖ξ i‖
  have hi : ‖ξ‖ = |ξ i₀| :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi₀) (norm_le_pi_norm ξ i₀)
  obtain ⟨ε, hε1, hε⟩ : ∃ ε : ℝ, |ε| = 1 ∧ ε * ξ i₀ = ‖ξ‖ := by
    rcases le_total 0 (ξ i₀) with h | h
    · exact ⟨1, abs_one, by rw [hi, abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by rw [abs_neg, abs_one], by rw [hi, abs_of_nonpos h, neg_one_mul]⟩
  -- the matrix with the single row `ε y`
  let E : (L → ℝ) → ι → L → ℝ := fun y i l ↦ if i = i₀ then ε * y l else 0
  have hEc : Continuous E := by
    refine continuous_pi fun i ↦ continuous_pi fun l ↦ ?_
    by_cases h : i = i₀ <;> simp only [E, h, if_true, if_false] <;> fun_prop
  have hEn : ∀ y, ‖E y‖ ≤ ‖y‖ := fun y ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l ↦ by
        by_cases h : i = i₀
        · simp only [E, h, if_true, norm_mul, Real.norm_eq_abs, hε1, one_mul]
          exact norm_le_pi_norm y l
        · simp only [E, h, if_false, norm_zero]; positivity
  let dot : (ι → L → ℝ) → L → ℝ := fun D l ↦ ∑ i, D i l * ξ i
  have hdc : Continuous dot := continuous_dot ξ
  have hdot : ∀ D y, dot (D + E y) = dot D + ‖ξ‖ • y := by
    intro D y
    funext l
    simp only [dot, E, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← hε]; ring
  let G : (ι → L → ℝ) → ℝ≥0∞ := (closedBall 0 b).indicator fun D ↦ Ψ (dot D)
  have hG : Measurable G := (hΨ.comp hdc.measurable).indicator measurableSet_closedBall
  let Φ : (L → ℝ) → ℝ≥0∞ := (closedBall 0 (C * ‖ξ‖)).indicator Ψ
  have hΦ : Measurable Φ := hΨ.indicator measurableSet_closedBall
  have hpt : ∀ D, ∀ y ∈ closedBall (0 : L → ℝ) 1,
      G (D + E y) ≤ (closedBall 0 (b + 1)).indicator (fun _ ↦ Φ (dot D + ‖ξ‖ • y)) D := by
    intro D y hy
    rw [mem_closedBall_zero_iff] at hy
    by_cases h : D + E y ∈ closedBall (0 : ι → L → ℝ) b
    · have hD : ‖D‖ ≤ b + 1 := by
        rw [mem_closedBall_zero_iff] at h
        calc ‖D‖ = ‖(D + E y) - E y‖ := by rw [add_sub_cancel_right]
          _ ≤ ‖D + E y‖ + ‖E y‖ := norm_sub_le _ _
          _ ≤ b + 1 := add_le_add h ((hEn y).trans hy)
      have hw : dot D + ‖ξ‖ • y ∈ closedBall (0 : L → ℝ) (C * ‖ξ‖) := by
        rw [mem_closedBall_zero_iff]
        calc ‖dot D + ‖ξ‖ • y‖ ≤ ‖dot D‖ + ‖‖ξ‖ • y‖ := norm_add_le _ _
          _ ≤ dm ι * ((b + 1) * ‖ξ‖) + ‖ξ‖ * 1 := by
              refine add_le_add ((norm_dot_le D ξ).trans (by gcongr)) ?_
              rw [norm_smul, norm_norm]; gcongr
          _ = (dm ι * (b + 1) + 1) * ‖ξ‖ := by ring
          _ ≤ C * ‖ξ‖ := by gcongr
      rw [indicator_of_mem (mem_closedBall_zero_iff.2 hD)]
      change (closedBall 0 b).indicator (fun D ↦ Ψ (dot D)) (D + E y) ≤ _
      rw [indicator_of_mem h, hdot]
      exact (indicator_of_mem hw Ψ).symm.le
    · change (closedBall 0 b).indicator (fun D ↦ Ψ (dot D)) (D + E y) ≤ _
      rw [indicator_of_notMem h]; exact bot_le
  have hvol : (1 : ℝ≥0∞) ≤ volume (closedBall (0 : L → ℝ) 1) := by
    rw [Real.volume_pi_closedBall _ zero_le_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by norm_num))
  have hsm : Measurable fun p : (L → ℝ) × (ι → L → ℝ) ↦ G (p.2 + E p.1) :=
    hG.comp (measurable_snd.add (hEc.measurable.comp measurable_fst))
  calc ∫⁻ D in closedBall (0 : ι → L → ℝ) b, Ψ (dot D) = ∫⁻ D, G D :=
        (lintegral_indicator measurableSet_closedBall _).symm
    _ ≤ volume (closedBall (0 : L → ℝ) 1) * ∫⁻ D, G D := le_mul_of_one_le_left' hvol
    _ = ∫⁻ y in closedBall (0 : L → ℝ) 1, ∫⁻ D, G (D + E y) := by
        simp only [lintegral_add_right_eq_self]
        rw [setLIntegral_const, mul_comm]
    _ = ∫⁻ D, ∫⁻ y in closedBall (0 : L → ℝ) 1, G (D + E y) :=
        lintegral_lintegral_swap (f := fun y D ↦ G (D + E y)) hsm.aemeasurable
    _ ≤ ∫⁻ D : ι → L → ℝ, (closedBall (0 : ι → L → ℝ) (b + 1)).indicator
          (fun _ ↦ ENNReal.ofReal ((‖ξ‖ ^ Fintype.card L)⁻¹) * ∫⁻ w, Φ w) D := by
        refine lintegral_mono fun D ↦ ?_
        refine (setLIntegral_mono' measurableSet_closedBall (hpt D)).trans ?_
        by_cases h : D ∈ closedBall (0 : ι → L → ℝ) (b + 1)
        · simp only [indicator_of_mem h]
          exact (setLIntegral_le_lintegral _ _).trans (lintegral_affine (dot D) hn Φ).le
        · simp only [indicator_of_notMem h, lintegral_zero, le_refl]
    _ = V * (ENNReal.ofReal ((‖ξ‖ ^ Fintype.card L)⁻¹) * ∫⁻ w, Φ w) := by
        exact (lintegral_indicator_const measurableSet_closedBall _).trans (mul_comm _ _)
    _ ≤ ENNReal.ofReal (C * ‖ξ‖ ^ (-dm L)) * ∫⁻ y in closedBall 0 (C * ‖ξ‖), Ψ y := by
        rw [lintegral_indicator measurableSet_closedBall, ← mul_assoc]
        gcongr
        rw [ENNReal.ofReal_mul (by positivity), Real.rpow_neg hn.le, Real.rpow_natCast]
        gcongr
        rw [← ENNReal.ofReal_toReal hVfin]
        exact ENNReal.ofReal_le_ofReal hCV

theorem measure_strip_le (b C θ : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ : θ < dm I) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ ω : Measure (M → I → ℝ), ω (closedBall 0 b)ᶜ = 0 →
      Growth ω (dm M * dm I - θ) C → ∀ (ζ : M → ℝ) (η : I → ℝ) (s : ℝ), 0 < s → s ≤ ‖ζ‖ →
        ω {X | ‖fun i ↦ η i + ∑ a, X a i * ζ a‖ ≤ s} ≤
          ENNReal.ofReal (C' * (s / ‖ζ‖) ^ (dm I - θ)) := by
  obtain ⟨C₀, hC₀, h0⟩ := lintegral_dot_le (ι := M) (L := I) (b + 1) (by linarith)
  obtain ⟨C₁, hC₁, hmass⟩ := mass_le_compact (isCompact_closedBall (0 : M → I → ℝ) b)
    (dm M * dm I - θ) C
  refine ⟨C * C₀ * (2 * (1 + dm M)) ^ Fintype.card I + 1, by positivity,
    fun ω hω hg ζ η s hs hsζ ↦ ?_⟩
  have : IsFiniteMeasure ω := ⟨(hmass ω hω hg).trans_lt ENNReal.ofReal_lt_top⟩
  have hz : 0 < ‖ζ‖ := hs.trans_le hsζ
  have hζ : ζ ≠ 0 := norm_pos_iff.1 hz
  set u : ℝ := s / ‖ζ‖ with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := (div_le_one hz).2 hsζ
  have hsu : s = u * ‖ζ‖ := by rw [hu]; field_simp
  let dot : (M → I → ℝ) → I → ℝ := fun X i ↦ ∑ a, X a i * ζ a
  have hdc : Continuous dot := continuous_dot ζ
  let S : Set (M → I → ℝ) := {X | ‖η + dot X‖ ≤ s} ∩ closedBall 0 b
  have hSm : MeasurableSet S :=
    (measurableSet_le (continuous_const.add hdc).norm.measurable measurable_const).inter
      measurableSet_closedBall
  have hS : ω {X | ‖fun i ↦ η i + ∑ a, X a i * ζ a‖ ≤ s} ≤ ω S := by
    have h1 : {X : M → I → ℝ | ‖fun i ↦ η i + ∑ a, X a i * ζ a‖ ≤ s} ⊆ S ∪ (closedBall 0 b)ᶜ := by
      intro X hX
      by_cases h : X ∈ closedBall (0 : M → I → ℝ) b
      · exact Or.inl ⟨hX, h⟩
      · exact Or.inr h
    calc _ ≤ ω S + ω (closedBall 0 b)ᶜ := (measure_mono h1).trans (measure_union_le _ _)
      _ = ω S := by rw [hω, add_zero]
  let Ψ : (I → ℝ) → ℝ≥0∞ := (closedBall (-η) ((1 + dm M) * s)).indicator fun _ ↦ 1
  have hΨ : Measurable Ψ := measurable_const.indicator measurableSet_closedBall
  have hpt : ∀ X', ω (S ∩ closedBall X' u) ≤ ENNReal.ofReal (C * u ^ (dm M * dm I - θ)) *
      (closedBall 0 (b + 1)).indicator (fun X' ↦ Ψ (dot X')) X' := by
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
      have h2 : dot X' ∈ closedBall (-η) ((1 + dm M) * s) := by
        rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]
        have h3 : dot X' + η = (η + dot X) - dot (X - X') := by
          funext i
          simp only [dot, Pi.add_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
          ring
        rw [h3]
        calc _ ≤ ‖η + dot X‖ + ‖dot (X - X')‖ := norm_sub_le _ _
          _ ≤ s + dm M * (u * ‖ζ‖) := by
              refine add_le_add hX1 ((norm_dot_le (X - X') ζ).trans ?_)
              gcongr
          _ = (1 + dm M) * s := by rw [← hsu]; ring
      rw [indicator_of_mem h1, show Ψ (dot X') = 1 from indicator_of_mem h2 _, mul_one]
      exact (measure_mono inter_subset_right).trans (hg X' u hu0 hu1)
  have hint : ∫⁻ X' in closedBall (0 : M → I → ℝ) (b + 1), Ψ (dot X') ≤
      ENNReal.ofReal (C₀ * ‖ζ‖ ^ (-dm I)) *
        ENNReal.ofReal ((2 * ((1 + dm M) * s)) ^ Fintype.card I) := by
    refine (h0 ζ hζ Ψ hΨ).trans ?_
    gcongr
    refine (setLIntegral_le_lintegral _ _).trans ?_
    change ∫⁻ x, (closedBall (-η) ((1 + dm M) * s)).indicator 1 x ≤ _
    rw [lintegral_indicator_one measurableSet_closedBall, Real.volume_pi_closedBall _ (by positivity)]
  set n : ℕ := Fintype.card M * Fintype.card I with hn
  have hmain : ENNReal.ofReal ((2 * u) ^ n) * ω S ≤ ENNReal.ofReal (C * u ^ (dm M * dm I - θ)) *
      (ENNReal.ofReal (C₀ * ‖ζ‖ ^ (-dm I)) *
        ENNReal.ofReal ((2 * ((1 + dm M) * s)) ^ Fintype.card I)) := by
    rw [ball_average ω hSm hu0.le]
    refine (lintegral_mono hpt).trans ?_
    have hm : Measurable ((closedBall (0 : M → I → ℝ) (b + 1)).indicator fun X' ↦ Ψ (dot X')) :=
      (hΨ.comp hdc.measurable).indicator measurableSet_closedBall
    rw [lintegral_const_mul _ hm,
      lintegral_indicator measurableSet_closedBall]
    gcongr
  refine hS.trans ?_
  have hp : 0 < (2 * u) ^ n := by positivity
  have h5 : ω S ≤ ENNReal.ofReal (((2 * u) ^ n)⁻¹ * (C * u ^ (dm M * dm I - θ) *
      (C₀ * ‖ζ‖ ^ (-dm I) * (2 * ((1 + dm M) * s)) ^ Fintype.card I))) := by
    rw [ENNReal.ofReal_mul (p := ((2 * u) ^ n)⁻¹) (by positivity),
      ENNReal.ofReal_mul (p := C * u ^ (dm M * dm I - θ)) (by positivity),
      ENNReal.ofReal_mul (p := C₀ * ‖ζ‖ ^ (-dm I)) (by positivity),
      ENNReal.ofReal_inv_of_pos hp, mul_comm (_)⁻¹,
      ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hp).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm (ω S)]
    exact hmain
  refine h5.trans (ENNReal.ofReal_le_ofReal ?_)
  have h6 : u ^ (dm M * dm I - θ) = u ^ n * u ^ (-θ) := by
    rw [sub_eq_add_neg, Real.rpow_add hu0, ← Real.rpow_natCast, hn]
    push_cast; rfl
  have h7 : ‖ζ‖ ^ (-dm I) * (2 * ((1 + dm M) * s)) ^ Fintype.card I =
      (2 * (1 + dm M)) ^ Fintype.card I * u ^ Fintype.card I := by
    rw [Real.rpow_neg hz.le, Real.rpow_natCast, hsu, ← mul_assoc, ← mul_assoc, mul_pow, mul_pow]
    field_simp
  have h8 : u ^ (dm I - θ) = u ^ Fintype.card I * u ^ (-θ) := by
    rw [sub_eq_add_neg, Real.rpow_add hu0, Real.rpow_natCast]
  have h9 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have h10 : ((2 * u) ^ n)⁻¹ * (C * u ^ (dm M * dm I - θ) *
      (C₀ * ‖ζ‖ ^ (-dm I) * (2 * ((1 + dm M) * s)) ^ Fintype.card I)) =
      ((2 : ℝ) ^ n)⁻¹ * (C * C₀ * (2 * (1 + dm M)) ^ Fintype.card I * u ^ (dm I - θ)) := by
    rw [mul_assoc C₀, h7, h6, h8, mul_pow]
    have : u ^ n ≠ 0 := by positivity
    field_simp
  rw [h10]
  calc _ ≤ 1 * (C * C₀ * (2 * (1 + dm M)) ^ Fintype.card I * u ^ (dm I - θ)) := by
        gcongr; exact inv_le_one_of_one_le₀ h9
    _ ≤ (C * C₀ * (2 * (1 + dm M)) ^ Fintype.card I + 1) * u ^ (dm I - θ) := by
        rw [one_mul]; gcongr; linarith

/-- The strip estimate for all widths. -/
private theorem strip_all (b C θ : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ : θ < dm I) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ ω : Measure (M → I → ℝ), ω (closedBall 0 b)ᶜ = 0 →
      Growth ω (dm M * dm I - θ) C → ω univ ≤ ENNReal.ofReal C' ∧
        ∀ (ζ : M → ℝ) (η : I → ℝ) (s : ℝ), 0 < s → 0 < ‖ζ‖ →
        ω {X | ‖fun i ↦ η i + ∑ a, X a i * ζ a‖ ≤ s} ≤
          ENNReal.ofReal (C' * (s / ‖ζ‖) ^ (dm I - θ)) := by
  obtain ⟨C₀, hC₀, h0⟩ := measure_strip_le (M := M) (I := I) b C θ hb hC hθ0 hθ
  obtain ⟨C₁, hC₁, h1⟩ := mass_le_compact (isCompact_closedBall (0 : M → I → ℝ) b)
    (dm M * dm I - θ) C
  refine ⟨C₀ + C₁, by positivity, fun ω hω hg ↦
    ⟨(h1 ω hω hg).trans (ENNReal.ofReal_le_ofReal (by linarith)), fun ζ η s hs hζ ↦ ?_⟩⟩
  rcases le_total s ‖ζ‖ with h | h
  · refine (h0 ω hω hg ζ η s hs h).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr; linarith
  · refine (measure_mono (subset_univ _)).trans ((h1 ω hω hg).trans (ENNReal.ofReal_le_ofReal ?_))
    have h2 : 1 ≤ (s / ‖ζ‖) ^ (dm I - θ) :=
      Real.one_le_rpow ((one_le_div hζ).2 h) (by linarith)
    calc C₁ ≤ C₁ * (s / ‖ζ‖) ^ (dm I - θ) := le_mul_of_one_le_right hC₁.le h2
      _ ≤ (C₀ + C₁) * (s / ‖ζ‖) ^ (dm I - θ) := by gcongr; linarith

private theorem dyadic_quot (i : ℕ) {z : ℝ} (hz : 0 < z) (a : ℝ) :
    ((2 : ℝ) ^ (i + 1) / z) ^ a = 2 ^ a * z ^ (-a) * ((2 : ℝ) ^ a) ^ i := by
  rw [Real.div_rpow (by positivity) hz.le, Real.rpow_neg hz.le, pow_succ,
    Real.mul_rpow (by positivity) two_pos.le, Real.rpow_pow_comm two_pos.le, div_eq_mul_inv]
  ring

private theorem dyadic_near (l y : ℝ) (hl : 0 ≤ l) (hy : 0 ≤ y) :
    ∃ i : ℕ, (2 : ℝ) ^ i ≤ 1 + y ∧ y ≤ 2 ^ (i + 1) ∧ (1 + y) ^ (-l) ≤ ((2 : ℝ) ^ (-l)) ^ i := by
  obtain ⟨i, h1, h2⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ 1 + y by linarith) one_lt_two
  refine ⟨i, h1, by linarith, ?_⟩
  rw [Real.rpow_pow_comm two_pos.le]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)

private theorem norm_ge_half {z a : ℝ} (hz : 1 ≤ z) (ha : 0 ≤ a) :
    z ^ (-a) ≤ 2 ^ a * (1 + z) ^ (-a) := by
  have h1 : (1 + z) / 2 ≤ z := by linarith
  calc z ^ (-a) ≤ ((1 + z) / 2) ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by linarith)
    _ = 2 ^ a * (1 + z) ^ (-a) := by
        rw [Real.div_rpow (by linarith) two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul,
          mul_comm]

private theorem small_freq {z a D : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1) (ha : 0 ≤ a) (hD : 0 ≤ D) :
    D ≤ D * 2 ^ a * (1 + z) ^ (-a) := by
  have h1 : (2 : ℝ) ^ (-a) ≤ (1 + z) ^ (-a) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  calc D = D * 2 ^ a * 2 ^ (-a) := by
        rw [mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ _ := by gcongr

private theorem weight_le_one {l y : ℝ} (hl : 0 ≤ l) (hy : 0 ≤ y) : (1 + y) ^ (-l) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)

theorem weight_high (b C θ l : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ : θ < dm I)
    (hl : dm I - θ < l) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ ω : Measure (M → I → ℝ), ω (closedBall 0 b)ᶜ = 0 →
      Growth ω (dm M * dm I - θ) C → ∀ (ζ : M → ℝ) (η : I → ℝ),
        ∫⁻ X, ENNReal.ofReal ((1 + ‖fun i ↦ η i + ∑ a, X a i * ζ a‖) ^ (-l)) ∂ω ≤
          ENNReal.ofReal (C' * (1 + ‖ζ‖) ^ (-(dm I - θ))) := by
  obtain ⟨C₀, hC₀, h0⟩ := strip_all (M := M) (I := I) b C θ hb hC hθ0 hθ
  set a : ℝ := dm I - θ with ha
  have ha0 : 0 < a := by linarith
  have hl0 : 0 ≤ l := by linarith
  set q : ℝ := (2 : ℝ) ^ (a - l) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hq2 : 0 < (1 - q)⁻¹ := inv_pos.2 (by linarith)
  refine ⟨C₀ * 2 ^ a + C₀ * 2 ^ a * (1 - q)⁻¹ * 2 ^ a, by positivity, fun ω hω hg ζ η ↦ ?_⟩
  obtain ⟨hmass, hstrip⟩ := h0 ω hω hg
  rcases le_total ‖ζ‖ 1 with hz | hz
  · calc _ ≤ ∫⁻ _, 1 ∂ω := lintegral_mono fun X ↦ by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (weight_le_one hl0 (norm_nonneg _))
      _ = ω univ := lintegral_one
      _ ≤ _ := hmass.trans (ENNReal.ofReal_le_ofReal
          ((small_freq (norm_nonneg ζ) hz ha0.le hC₀.le).trans (by
            gcongr
            exact le_add_of_nonneg_right (by positivity))))
  · have hz0 : 0 < ‖ζ‖ := by linarith
    let y : (M → I → ℝ) → ℝ := fun X ↦ ‖fun i ↦ η i + ∑ a, X a i * ζ a‖
    have hy : Measurable y := by
      have : Continuous y := by fun_prop
      exact this.measurable
    have hm : ∀ i : ℕ, MeasurableSet {X | y X ≤ 2 ^ (i + 1)} := fun i ↦
      measurableSet_le hy measurable_const
    have hpt : ∀ X, ENNReal.ofReal ((1 + y X) ^ (-l)) ≤ ∑' i : ℕ,
        ({X | y X ≤ 2 ^ (i + 1)}).indicator (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ (-l)) ^ i)) X := by
      intro X
      obtain ⟨i, -, h2, h3⟩ := dyadic_near l (y X) hl0 (norm_nonneg _)
      refine le_trans ?_ (ENNReal.le_tsum i)
      rw [indicator_of_mem (show X ∈ {X | y X ≤ 2 ^ (i + 1)} from h2)]
      exact ENNReal.ofReal_le_ofReal h3
    calc _ ≤ ∫⁻ X, ∑' i : ℕ, ({X | y X ≤ 2 ^ (i + 1)}).indicator
            (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ (-l)) ^ i)) X ∂ω := lintegral_mono hpt
      _ = ∑' i : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-l)) ^ i) * ω {X | y X ≤ 2 ^ (i + 1)} := by
          rw [lintegral_tsum fun i ↦ (measurable_const.indicator (hm i)).aemeasurable]
          exact tsum_congr fun i ↦ lintegral_indicator_const (hm i) _
      _ ≤ ∑' i : ℕ, ENNReal.ofReal (C₀ * 2 ^ a * ‖ζ‖ ^ (-a) * q ^ i) := by
          refine ENNReal.tsum_le_tsum fun i ↦ ?_
          refine (mul_le_mul_right (hstrip ζ η (2 ^ (i + 1)) (by positivity) hz0) _).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity), dyadic_quot i hz0, hq, sub_eq_add_neg,
            Real.rpow_add two_pos, mul_pow]
          exact (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
      _ = ENNReal.ofReal (C₀ * 2 ^ a * ‖ζ‖ ^ (-a) * (1 - q)⁻¹) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity)
            ((summable_geometric_of_lt_one hq0.le hq1).mul_left _), tsum_mul_left,
            tsum_geometric_of_lt_one hq0.le hq1]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          calc C₀ * 2 ^ a * ‖ζ‖ ^ (-a) * (1 - q)⁻¹
              ≤ C₀ * 2 ^ a * (2 ^ a * (1 + ‖ζ‖) ^ (-a)) * (1 - q)⁻¹ := by
                gcongr; exact norm_ge_half hz ha0.le
            _ = C₀ * 2 ^ a * (1 - q)⁻¹ * 2 ^ a * (1 + ‖ζ‖) ^ (-a) := by ring
            _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity))

theorem weight_low (b C θ l : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ : θ < dm I)
    (hl0 : 0 ≤ l) (hl : l < dm I - θ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ ω : Measure (M → I → ℝ), ω (closedBall 0 b)ᶜ = 0 →
      Growth ω (dm M * dm I - θ) C → ∀ (ζ : M → ℝ) (η : I → ℝ),
        ∫⁻ X, ENNReal.ofReal ((1 + ‖fun i ↦ η i + ∑ a, X a i * ζ a‖) ^ (-l)) ∂ω ≤
          ENNReal.ofReal (C' * (1 + ‖ζ‖) ^ (-l)) := by
  obtain ⟨C₀, hC₀, h0⟩ := strip_all (M := M) (I := I) b C θ hb hC hθ0 hθ
  set a : ℝ := dm I - θ with ha
  have ha0 : 0 < a := by linarith
  set q : ℝ := (2 : ℝ) ^ (a - l) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : 1 < q := Real.one_lt_rpow one_lt_two (by linarith)
  have hq2 : 0 < q / (q - 1) := div_pos hq0 (by linarith)
  refine ⟨C₀ * 2 ^ l + (C₀ + C₀ * 2 ^ a * (q / (q - 1))) * 2 ^ l, by positivity,
    fun ω hω hg ζ η ↦ ?_⟩
  obtain ⟨hmass, hstrip⟩ := h0 ω hω hg
  rcases le_total ‖ζ‖ 1 with hz | hz
  · calc _ ≤ ∫⁻ _, 1 ∂ω := lintegral_mono fun X ↦ by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (weight_le_one hl0 (norm_nonneg _))
      _ = ω univ := lintegral_one
      _ ≤ _ := hmass.trans (ENNReal.ofReal_le_ofReal
          ((small_freq (norm_nonneg ζ) hz hl0 hC₀.le).trans (by
            gcongr
            exact le_add_of_nonneg_right (by positivity))))
  · have hz0 : 0 < ‖ζ‖ := by linarith
    let y : (M → I → ℝ) → ℝ := fun X ↦ ‖fun i ↦ η i + ∑ a, X a i * ζ a‖
    have hy : Measurable y := by
      have : Continuous y := by fun_prop
      exact this.measurable
    have hm : ∀ i : ℕ, MeasurableSet {X | y X ≤ 2 ^ (i + 1)} := fun i ↦
      measurableSet_le hy measurable_const
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hz one_lt_two
    have hpt : ∀ X, ENNReal.ofReal ((1 + y X) ^ (-l)) ≤ ENNReal.ofReal (‖ζ‖ ^ (-l)) +
        ∑ i ∈ Finset.range (n + 1),
          ({X | y X ≤ 2 ^ (i + 1)}).indicator (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ (-l)) ^ i)) X := by
      intro X
      rcases le_total ‖ζ‖ (1 + y X) with h | h
      · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
        exact Real.rpow_le_rpow_of_nonpos hz0 h (by linarith)
      · obtain ⟨i, h1, h2, h3⟩ := dyadic_near l (y X) hl0 (norm_nonneg _)
        have hi : i ∈ Finset.range (n + 1) := by
          rw [Finset.mem_range]
          exact (pow_lt_pow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 ((h1.trans h).trans_lt hn2)
        refine le_add_left (le_trans ?_ (Finset.single_le_sum
          (f := fun i ↦ ({X | y X ≤ 2 ^ (i + 1)}).indicator
            (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ (-l)) ^ i)) X) (fun _ _ ↦ bot_le) hi))
        rw [indicator_of_mem (show X ∈ {X | y X ≤ 2 ^ (i + 1)} from h2)]
        exact ENNReal.ofReal_le_ofReal h3
    have hgeom : ∑ i ∈ Finset.range (n + 1), q ^ i ≤ q / (q - 1) * ‖ζ‖ ^ (a - l) := by
      rw [geom_sum_eq hq1.ne', div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have h1 : q ^ n ≤ ‖ζ‖ ^ (a - l) := by
        rw [hq, Real.rpow_pow_comm two_pos.le]
        exact Real.rpow_le_rpow (by positivity) hn1 (by linarith)
      calc q ^ (n + 1) - 1 ≤ q * q ^ n := by rw [pow_succ]; linarith
        _ ≤ _ := by gcongr
    calc _ ≤ ∫⁻ X, (ENNReal.ofReal (‖ζ‖ ^ (-l)) + ∑ i ∈ Finset.range (n + 1),
            ({X | y X ≤ 2 ^ (i + 1)}).indicator
              (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ (-l)) ^ i)) X) ∂ω := lintegral_mono hpt
      _ = ENNReal.ofReal (‖ζ‖ ^ (-l)) * ω univ + ∑ i ∈ Finset.range (n + 1),
            ENNReal.ofReal (((2 : ℝ) ^ (-l)) ^ i) * ω {X | y X ≤ 2 ^ (i + 1)} := by
          rw [lintegral_add_left measurable_const, lintegral_const,
            lintegral_finsetSum _ fun i _ ↦ measurable_const.indicator (hm i)]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ lintegral_indicator_const (hm i) _
      _ ≤ ENNReal.ofReal (‖ζ‖ ^ (-l)) * ENNReal.ofReal C₀ + ∑ i ∈ Finset.range (n + 1),
            ENNReal.ofReal (C₀ * 2 ^ a * ‖ζ‖ ^ (-a) * q ^ i) := by
          refine add_le_add (by gcongr) (Finset.sum_le_sum fun i _ ↦ ?_)
          refine (mul_le_mul_right (hstrip ζ η (2 ^ (i + 1)) (by positivity) hz0) _).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity), dyadic_quot i hz0, hq, sub_eq_add_neg,
            Real.rpow_add two_pos, mul_pow]
          exact (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
      _ = ENNReal.ofReal (‖ζ‖ ^ (-l) * C₀ + C₀ * 2 ^ a * ‖ζ‖ ^ (-a) *
            ∑ i ∈ Finset.range (n + 1), q ^ i) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity,
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun i _ ↦ by positivity),
            Finset.mul_sum]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          have h1 : ‖ζ‖ ^ (-a) * ‖ζ‖ ^ (a - l) = ‖ζ‖ ^ (-l) := by
            rw [← Real.rpow_add hz0]; congr 1; ring
          calc ‖ζ‖ ^ (-l) * C₀ + C₀ * 2 ^ a * ‖ζ‖ ^ (-a) * ∑ i ∈ Finset.range (n + 1), q ^ i
              ≤ ‖ζ‖ ^ (-l) * C₀ + C₀ * 2 ^ a * ‖ζ‖ ^ (-a) *
                  (q / (q - 1) * ‖ζ‖ ^ (a - l)) := by gcongr
            _ = (C₀ + C₀ * 2 ^ a * (q / (q - 1))) * (‖ζ‖ ^ (-a) * ‖ζ‖ ^ (a - l)) +
                  C₀ * (‖ζ‖ ^ (-l) - ‖ζ‖ ^ (-a) * ‖ζ‖ ^ (a - l)) := by ring
            _ = (C₀ + C₀ * 2 ^ a * (q / (q - 1))) * ‖ζ‖ ^ (-l) := by rw [h1]; ring
            _ ≤ (C₀ + C₀ * 2 ^ a * (q / (q - 1))) * (2 ^ l * (1 + ‖ζ‖) ^ (-l)) := by
                gcongr; exact norm_ge_half hz hl0
            _ = (C₀ + C₀ * 2 ^ a * (q / (q - 1))) * 2 ^ l * (1 + ‖ζ‖) ^ (-l) := by ring
            _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity))

end NullSec
