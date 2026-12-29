-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Tools

/-!
# From boxes to Gaussian weights

A bound for the masses of boxes bounds the Gaussian energy.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

theorem box_gauss (e₁ e₂ CF : ℝ) (hCF : 0 ≤ CF) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ σ : Measure (κ ⊕ M → ℝ), σ univ ≤ 1 → σ (closedBall 0 (1 / 2))ᶜ = 0 →
      ∀ A : M → κ → ℝ, (∀ᵐ x ∂σ, ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ 1 →
        σ {z | ‖PA A (z - x)‖ ≤ r ∧ ∀ i, |z (Sum.inl i) - x (Sum.inl i)| ≤ R} ≤
          ENNReal.ofReal (CF * r ^ e₁ * R ^ e₂)) →
      ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ 1 →
        ∫⁻ x, ∫⁻ z, ENNReal.ofReal (Real.exp (-Real.pi * (nsq (PA A (x - z)) / r ^ 2 +
          (∑ i, (x (Sum.inl i) - z (Sum.inl i)) ^ 2) / R ^ 2))) ∂σ ∂σ ≤
          ENNReal.ofReal (C₁ * r ^ e₁ * R ^ e₂) := by
  set e : ℝ := |e₁| + |e₂| with he
  obtain ⟨S, hS, hsum⟩ := shw_sum e
  refine ⟨S * (CF + 1), by positivity, fun σ hσ1 hσK A hbox r R hr hrR hR ↦ ?_⟩
  have hR0 : 0 < R := hr.trans_le hrR
  have hr1 : r ≤ 1 := hrR.trans hR
  have hW : 0 < r ^ e₁ * R ^ e₂ := by positivity
  have hsup : ∀ᵐ z ∂σ, z ∈ closedBall (0 : κ ⊕ M → ℝ) (1 / 2) := by
    rw [ae_iff]; exact hσK
  have hin : ∀ᵐ x ∂σ, ∫⁻ z, ENNReal.ofReal (Real.exp (-Real.pi * (nsq (PA A (x - z)) / r ^ 2 +
      (∑ i, (x (Sum.inl i) - z (Sum.inl i)) ^ 2) / R ^ 2))) ∂σ ≤
        ENNReal.ofReal (S * (CF + 1) * r ^ e₁ * R ^ e₂) := by
    filter_upwards [hbox, hsup] with x hx hxK
    let q : (κ ⊕ M → ℝ) → ℝ := fun z ↦
      max (‖PA A (x - z)‖ / r) (‖fun i ↦ x (Sum.inl i) - z (Sum.inl i)‖ / R)
    have hq0 : ∀ z, 0 ≤ q z := fun z ↦ le_max_of_le_left (by positivity)
    have hqm : Measurable q := by
      have h1 : Continuous fun z : κ ⊕ M → ℝ ↦ PA A (x - z) :=
        (continuous_PA A).comp (continuous_const.sub continuous_id)
      have h2 : Continuous fun z : κ ⊕ M → ℝ ↦ fun i ↦ x (Sum.inl i) - z (Sum.inl i) := by fun_prop
      exact ((h1.norm.div_const _).max (h2.norm.div_const _)).measurable
    have hexp : ∀ z, Real.exp (-Real.pi * (nsq (PA A (x - z)) / r ^ 2 +
        (∑ i, (x (Sum.inl i) - z (Sum.inl i)) ^ 2) / R ^ 2)) ≤ Real.exp (-Real.pi * q z ^ 2) := by
      intro z
      refine Real.exp_le_exp.2 ?_
      have h1 : (‖PA A (x - z)‖ / r) ^ 2 ≤ nsq (PA A (x - z)) / r ^ 2 := by
        rw [div_pow]; gcongr; exact norm_sq_le_nsq _
      have h2 : (‖fun i ↦ x (Sum.inl i) - z (Sum.inl i)‖ / R) ^ 2 ≤
          (∑ i, (x (Sum.inl i) - z (Sum.inl i)) ^ 2) / R ^ 2 := by
        rw [div_pow]; gcongr; exact norm_sq_le_nsq fun i ↦ x (Sum.inl i) - z (Sum.inl i)
      have h3 : q z ^ 2 ≤ (‖PA A (x - z)‖ / r) ^ 2 +
          (‖fun i ↦ x (Sum.inl i) - z (Sum.inl i)‖ / R) ^ 2 := by
        rcases max_choice (‖PA A (x - z)‖ / r) (‖fun i ↦ x (Sum.inl i) - z (Sum.inl i)‖ / R) with
          h | h <;> simp only [q, h] <;> nlinarith [sq_nonneg (‖PA A (x - z)‖ / r),
            sq_nonneg (‖fun i ↦ x (Sum.inl i) - z (Sum.inl i)‖ / R)]
      nlinarith [Real.pi_pos]
    have hB : ∀ i : ℕ, σ {z | q z ≤ 2 ^ i} ≤
        ENNReal.ofReal ((2 : ℝ) ^ (i * e) * ((CF + 1) * (r ^ e₁ * R ^ e₂))) := by
      intro i
      have h2i : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
      have h2i0 : (0 : ℝ) < 2 ^ i := by positivity
      have hpow : (2 : ℝ) ^ (i * e) = ((2 : ℝ) ^ i) ^ |e₁| * ((2 : ℝ) ^ i) ^ |e₂| := by
        rw [← Real.rpow_add h2i0, ← he, ← Real.rpow_natCast 2 i, ← Real.rpow_mul two_pos.le]
      by_cases hir : 2 ^ i * r ≤ 1
      · have hsub : {z | q z ≤ 2 ^ i} ∩ closedBall (0 : κ ⊕ M → ℝ) (1 / 2) ⊆
            {z | ‖PA A (z - x)‖ ≤ 2 ^ i * r ∧
              ∀ k, |z (Sum.inl k) - x (Sum.inl k)| ≤ min (2 ^ i * R) 1} := by
          rintro z ⟨hz, hzK⟩
          have hz' : q z ≤ 2 ^ i := hz
          refine ⟨?_, fun k ↦ le_min ?_ ?_⟩
          · have h1 := (div_le_iff₀ hr).1 ((le_max_left _ _).trans hz')
            have h2 : PA A (z - x) = -PA A (x - z) := by rw [PA_sub, PA_sub, neg_sub]
            rwa [h2, norm_neg]
          · have h1 := (div_le_iff₀ hR0).1 ((le_max_right _ _).trans hz')
            have h2 := (norm_le_pi_norm (fun i ↦ x (Sum.inl i) - z (Sum.inl i)) k).trans h1
            rwa [Real.norm_eq_abs, abs_sub_comm] at h2
          · have h1 := (norm_le_pi_norm z (Sum.inl k)).trans (mem_closedBall_zero_iff.1 hzK)
            have h2 := (norm_le_pi_norm x (Sum.inl k)).trans (mem_closedBall_zero_iff.1 hxK)
            rw [Real.norm_eq_abs] at h1 h2
            rw [abs_le] at h1 h2 ⊢
            constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        have h3 : σ {z | q z ≤ 2 ^ i} ≤ σ ({z | q z ≤ 2 ^ i} ∩ closedBall 0 (1 / 2)) := by
          rw [measure_inter_conull (by simpa using hσK)]
        have hRm : 2 ^ i * r ≤ min (2 ^ i * R) 1 := le_min (by gcongr) hir
        have hRm0 : 0 < min (2 ^ i * R) 1 := lt_min (by positivity) one_pos
        refine (h3.trans (measure_mono hsub)).trans ((hx _ _ (by positivity) hRm
          (min_le_right _ _)).trans (ENNReal.ofReal_le_ofReal ?_))
        have h4 : (2 ^ i * r) ^ e₁ ≤ ((2 : ℝ) ^ i) ^ |e₁| * r ^ e₁ := by
          rw [Real.mul_rpow h2i0.le hr.le]
          gcongr
          all_goals first | exact h2i | exact le_abs_self _
        have h5 : (min (2 ^ i * R) 1) ^ e₂ ≤ ((2 : ℝ) ^ i) ^ |e₂| * R ^ e₂ := by
          have h6 : (min (2 ^ i * R) 1) = (min (2 ^ i * R) 1 / R) * R := by field_simp
          have h7 : 1 ≤ min (2 ^ i * R) 1 / R := by
            rw [le_div_iff₀ hR0, one_mul]
            exact le_min (le_mul_of_one_le_left hR0.le h2i) hR
          have h8 : min (2 ^ i * R) 1 / R ≤ 2 ^ i := by
            rw [div_le_iff₀ hR0]; exact min_le_left _ _
          rw [h6, Real.mul_rpow (by positivity) hR0.le]
          gcongr
          calc (min (2 ^ i * R) 1 / R) ^ e₂ ≤ (min (2 ^ i * R) 1 / R) ^ |e₂| :=
                Real.rpow_le_rpow_of_exponent_le h7 (le_abs_self _)
            _ ≤ ((2 : ℝ) ^ i) ^ |e₂| := Real.rpow_le_rpow (by positivity) h8 (abs_nonneg _)
        calc CF * (2 ^ i * r) ^ e₁ * (min (2 ^ i * R) 1) ^ e₂
            ≤ CF * (((2 : ℝ) ^ i) ^ |e₁| * r ^ e₁) * (((2 : ℝ) ^ i) ^ |e₂| * R ^ e₂) := by gcongr
          _ = (2 : ℝ) ^ (i * e) * (CF * (r ^ e₁ * R ^ e₂)) := by rw [hpow]; ring
          _ ≤ _ := by gcongr; linarith
      · refine ((measure_mono (subset_univ _)).trans hσ1).trans ?_
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [not_le] at hir
        have h1 : r ^ |e₁| ≤ r ^ e₁ := Real.rpow_le_rpow_of_exponent_ge hr hr1 (le_abs_self _)
        have h2 : r ^ |e₂| ≤ R ^ e₂ := (Real.rpow_le_rpow hr.le hrR (abs_nonneg _)).trans
          (Real.rpow_le_rpow_of_exponent_ge hR0 hR (le_abs_self _))
        have h3 : 1 ≤ (2 ^ i * r) ^ |e₁| := Real.one_le_rpow hir.le (abs_nonneg _)
        have h4 : 1 ≤ (2 ^ i * r) ^ |e₂| := Real.one_le_rpow hir.le (abs_nonneg _)
        rw [Real.mul_rpow h2i0.le hr.le] at h3 h4
        calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
          _ ≤ (((2 : ℝ) ^ i) ^ |e₁| * r ^ |e₁|) * (((2 : ℝ) ^ i) ^ |e₂| * r ^ |e₂|) := by gcongr
          _ ≤ (((2 : ℝ) ^ i) ^ |e₁| * r ^ e₁) * (((2 : ℝ) ^ i) ^ |e₂| * R ^ e₂) := by gcongr
          _ = (2 : ℝ) ^ (i * e) * (1 * (r ^ e₁ * R ^ e₂)) := by rw [hpow]; ring
          _ ≤ _ := by gcongr; linarith
    refine (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hexp z)).trans
      ((lintegral_exp_shell σ q hqm hq0 _ hB).trans ?_)
    have h1 : ∀ i : ℕ, ENNReal.ofReal (shw i) *
        ENNReal.ofReal ((2 : ℝ) ^ (i * e) * ((CF + 1) * (r ^ e₁ * R ^ e₂))) =
        ENNReal.ofReal (shw i * (2 : ℝ) ^ (i * e)) *
          ENNReal.ofReal ((CF + 1) * (r ^ e₁ * R ^ e₂)) := fun i ↦ by
      rw [← ENNReal.ofReal_mul (shw_pos i).le, ← ENNReal.ofReal_mul
        (mul_nonneg (shw_pos i).le (by positivity)), mul_assoc]
    simp only [h1]
    rw [ENNReal.tsum_mul_right]
    refine (mul_le_mul_left hsum _).trans ?_
    rw [← ENNReal.ofReal_mul hS.le]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  calc _ ≤ ∫⁻ _, ENNReal.ofReal (S * (CF + 1) * r ^ e₁ * R ^ e₂) ∂σ := lintegral_mono_ae hin
    _ = ENNReal.ofReal (S * (CF + 1) * r ^ e₁ * R ^ e₂) * σ univ := lintegral_const _
    _ ≤ _ := mul_le_of_le_one_right bot_le hσ1

end NullSec
