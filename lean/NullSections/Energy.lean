-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Gauss
public import NullSections.Tools

/-!
# Energies of measures with a ball bound

Gaussian energies and weighted Fourier integrals.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

private theorem ball_mass_all (R s C : ℝ) (hC : 0 ≤ C) (hs : 0 ≤ s) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ ρ : Measure (ι → ℝ), ρ (closedBall 0 R)ᶜ = 0 → Growth ρ s C →
      ∀ (x : ι → ℝ) (u : ℝ), 0 < u → ρ (closedBall x u) ≤ ENNReal.ofReal (C₁ * u ^ s) := by
  obtain ⟨C₀, hC₀, h0⟩ := mass_le_compact (isCompact_closedBall (0 : ι → ℝ) R) s C
  refine ⟨C + C₀, by positivity, fun ρ hρ hg x u hu ↦ ?_⟩
  rcases le_total u 1 with h | h
  · refine (hg x u hu h).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr; linarith
  · refine (measure_mono (subset_univ _)).trans ((h0 ρ hρ hg).trans (ENNReal.ofReal_le_ofReal ?_))
    calc C₀ ≤ C₀ * u ^ s := le_mul_of_one_le_right hC₀.le (Real.one_le_rpow h hs)
      _ ≤ _ := by gcongr; linarith

theorem ball_energy (R s C : ℝ) (hC : 0 ≤ C) (hs : 0 ≤ s) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ ρ : Measure (ι → ℝ), IsFiniteMeasure ρ → ρ (closedBall 0 R)ᶜ = 0 →
      Growth ρ s C → ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : ι → ℝ,
        ∫⁻ y, ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, ((x i - y i) / t) ^ 2)) ∂ρ ≤
          ENNReal.ofReal (C₁ * t ^ s) := by
  obtain ⟨C₀, hC₀, h0⟩ := ball_mass_all (ι := ι) R s C hC hs
  obtain ⟨S, hS, hsum⟩ := shw_sum s
  refine ⟨C₀ * S, by positivity, fun ρ _ hρ hg t ht _ x ↦ ?_⟩
  have hm : Measurable fun y : ι → ℝ ↦ ‖x - y‖ / t := by
    have : Continuous fun y : ι → ℝ ↦ ‖x - y‖ / t := by fun_prop
    exact this.measurable
  have hball : ∀ i : ℕ, ρ {y | ‖x - y‖ / t ≤ 2 ^ i} ≤
      ENNReal.ofReal (C₀ * t ^ s) * ENNReal.ofReal ((2 : ℝ) ^ (i * s)) := by
    intro i
    have h1 : {y | ‖x - y‖ / t ≤ 2 ^ i} = closedBall x (2 ^ i * t) := by
      ext y
      change ‖x - y‖ / t ≤ 2 ^ i ↔ dist y x ≤ 2 ^ i * t
      rw [div_le_iff₀ ht, dist_comm, dist_eq_norm]
    rw [h1, ← ENNReal.ofReal_mul (by positivity)]
    refine (h0 ρ hρ hg x _ (by positivity)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [Real.mul_rpow (by positivity) ht.le, Real.rpow_mul two_pos.le, Real.rpow_natCast]
    ring
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (-Real.pi * (‖x - y‖ / t) ^ 2)) ∂ρ := by
        refine lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have h1 : (‖x - y‖ / t) ^ 2 ≤ ∑ i, ((x i - y i) / t) ^ 2 := by
          have h2 := norm_sq_le_nsq (x - y)
          simp only [div_pow, ← Finset.sum_div]
          gcongr
          simpa [nsq] using h2
        nlinarith [Real.pi_pos]
    _ ≤ ∑' i : ℕ, ENNReal.ofReal (shw i) *
          (ENNReal.ofReal (C₀ * t ^ s) * ENNReal.ofReal ((2 : ℝ) ^ (i * s))) :=
        lintegral_exp_shell ρ _ hm (fun y ↦ by positivity) _ hball
    _ = ENNReal.ofReal (C₀ * t ^ s) * ∑' i : ℕ, ENNReal.ofReal (shw i * (2 : ℝ) ^ (i * s)) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun i ↦ ?_
        rw [ENNReal.ofReal_mul (shw_pos i).le]
        ring
    _ ≤ ENNReal.ofReal (C₀ * t ^ s) * ENNReal.ofReal S := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

theorem mass_le (R s C : ℝ) (hC : 0 ≤ C) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ ρ : Measure (ι → ℝ), ρ (closedBall 0 R)ᶜ = 0 → Growth ρ s C →
      ρ univ ≤ ENNReal.ofReal C₁ :=
  mass_le_compact (isCompact_closedBall (0 : ι → ℝ) R) s C

theorem weighted_energy (R s C e : ℝ) (hC : 0 ≤ C) (hs : 0 ≤ s) (he : e + dm ι < s) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ ρ : Measure (ι → ℝ), IsFiniteMeasure ρ → ρ (closedBall 0 R)ᶜ = 0 →
      Growth ρ s C →
        ∫⁻ ξ, ‖ft ρ ξ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ξ‖) ^ e) ≤ ENNReal.ofReal C₁ := by
  obtain ⟨C₀, hC₀, h0⟩ := mass_le (ι := ι) R s C hC
  obtain ⟨C₂, hC₂, h2⟩ := ball_energy (ι := ι) R s C hC hs
  obtain ⟨C₃, hC₃, h3⟩ := weight_le_gauss (ι := ι) e
  set q : ℝ := (2 : ℝ) ^ (e + dm ι - s) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hq2 : 0 < (1 - q)⁻¹ := inv_pos.2 (by linarith)
  refine ⟨C₃ * C₂ * C₀ * (1 - q)⁻¹, by positivity, fun ρ hfin hρ hg ↦ ?_⟩
  have hft : Measurable fun ξ ↦ ‖ft ρ ξ‖ₑ ^ 2 := ((continuous_ft ρ).measurable.enorm).pow_const 2
  have hterm : ∀ i : ℕ, ∫⁻ ξ, ‖ft ρ ξ‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ i * 1 * ξ j) ^ 2)) ≤
        ENNReal.ofReal (((2 : ℝ) ^ (dm ι - s)) ^ i * (C₂ * C₀)) := by
    intro i
    have ht : (0 : ℝ) < (2 : ℝ)⁻¹ ^ i * 1 := by positivity
    have ht1 : (2 : ℝ)⁻¹ ^ i * 1 ≤ 1 := by
      rw [mul_one]; exact pow_le_one₀ (by norm_num) (by norm_num)
    rw [lintegral_ft_gauss ρ (fun _ ↦ (2 : ℝ)⁻¹ ^ i * 1) fun _ ↦ ht]
    calc _ ≤ ENNReal.ofReal (∏ _j : ι, ((2 : ℝ)⁻¹ ^ i * 1)⁻¹) *
          ∫⁻ _, ENNReal.ofReal (C₂ * ((2 : ℝ)⁻¹ ^ i * 1) ^ s) ∂ρ := by
          gcongr with x
          exact h2 ρ hfin hρ hg _ ht ht1 x
      _ ≤ ENNReal.ofReal (∏ _j : ι, ((2 : ℝ)⁻¹ ^ i * 1)⁻¹) *
          (ENNReal.ofReal (C₂ * ((2 : ℝ)⁻¹ ^ i * 1) ^ s) * ENNReal.ofReal C₀) := by
          rw [lintegral_const]
          gcongr
          exact h0 ρ hρ hg
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h4 : (((2 : ℝ)⁻¹ ^ i * 1) ^ s) = ((2 : ℝ) ^ (-s)) ^ i := by
            rw [mul_one, ← Real.rpow_pow_comm (by norm_num), Real.inv_rpow two_pos.le,
              Real.rpow_neg two_pos.le]
          have h5 : ∏ _j : ι, ((2 : ℝ)⁻¹ ^ i * 1)⁻¹ = ((2 : ℝ) ^ dm ι) ^ i := by
            rw [Finset.prod_const, Finset.card_univ, mul_one, ← inv_pow, inv_inv, ← pow_mul,
              mul_comm, pow_mul, dm, Real.rpow_natCast]
          rw [h4, h5, sub_eq_add_neg, Real.rpow_add two_pos, mul_pow]
          ring
  calc _ ≤ ∫⁻ ξ, ∑' i : ℕ, ENNReal.ofReal (C₃ * ((2 : ℝ) ^ e) ^ i) * (‖ft ρ ξ‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ i * 1 * ξ j) ^ 2))) := by
        refine lintegral_mono fun ξ ↦ ?_
        have h4 := h3 1 ξ one_pos
        rw [one_mul] at h4
        refine (mul_le_mul_right h4 _).trans (le_of_eq ?_)
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun i ↦ by ring
    _ = ∑' i : ℕ, ENNReal.ofReal (C₃ * ((2 : ℝ) ^ e) ^ i) * ∫⁻ ξ, ‖ft ρ ξ‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ i * 1 * ξ j) ^ 2)) := by
        have hm : ∀ i : ℕ, Measurable fun ξ : ι → ℝ ↦ ‖ft ρ ξ‖ₑ ^ 2 *
            ENNReal.ofReal (Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ i * 1 * ξ j) ^ 2)) :=
          fun i ↦ hft.mul (by fun_prop)
        rw [lintegral_tsum fun i ↦ ((hm i).const_mul _).aemeasurable]
        exact tsum_congr fun i ↦ lintegral_const_mul _ (hm i)
    _ ≤ ∑' i : ℕ, ENNReal.ofReal (C₃ * C₂ * C₀ * q ^ i) := by
        refine ENNReal.tsum_le_tsum fun i ↦ (mul_le_mul_right (hterm i) _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (by positivity), hq, add_sub_assoc, Real.rpow_add two_pos, mul_pow]
        congr 1; ring
    _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity)
          ((summable_geometric_of_lt_one hq0.le hq1).mul_left _), tsum_mul_left,
          tsum_geometric_of_lt_one hq0.le hq1]

end NullSec
