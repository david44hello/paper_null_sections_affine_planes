-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.ExpRecords

/-!
# The exponent of the projections

Comparison of the masses of cubes for the average, for one test measure and for its projection.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

private theorem cube_subset_ball (N : ℕ) (x : ι → ℝ) : cube N x ⊆ closedBall x ((2 : ℝ)⁻¹ ^ N) := by
  intro z hz
  rw [mem_closedBall, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun (show cell N z = cell N x from hz) i)
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  rw [← mul_sub, abs_mul, abs_of_pos h2] at h1
  rw [Pi.sub_apply, Real.norm_eq_abs, inv_pow, ← one_div, le_div_iff₀ h2, mul_comm]
  exact h1.le

private theorem cube_mass (α : Measure (ι → ℝ)) (s C : ℝ) (hg : Growth α s C) (N : ℕ) (x : ι → ℝ) :
    α (cube N x) ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(s * N))) := by
  refine (measure_mono (cube_subset_ball N x)).trans ((hg x _ (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
  rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
    ← Real.rpow_neg two_pos.le, mul_comm s]

private theorem growth_bind (ω : Measure (M → κ → ℝ)) (σ : Kernel (M → κ → ℝ) (κ ⊕ M → ℝ))
    (s C c₀ : ℝ) (hC : 0 ≤ C) (hω : ω univ ≤ ENNReal.ofReal c₀) (hσs : ∀ A, Growth (σ A) s C) :
    Growth (ω.bind σ) s (C * c₀) := by
  intro x u hu hu1
  rw [Measure.bind_apply isClosed_closedBall.measurableSet σ.measurable.aemeasurable]
  refine (lintegral_mono fun A ↦ hσs A x u hu hu1).trans ?_
  rw [lintegral_const]
  refine (mul_le_mul_right hω _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private theorem eventually_le_rpow (C δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, C ≤ (2 : ℝ) ^ (δ * N) := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ) ^ δ) (Real.one_lt_rpow one_lt_two hδ)
  filter_upwards [h.eventually_ge_atTop C] with N hN
  rwa [Real.rpow_mul two_pos.le, Real.rpow_natCast]

/-- The exponents in the estimate of the omitted samples. -/
private theorem omit_real (C₄ c₀ dim η : ℝ) (hC₄ : 0 < C₄) (hc₀ : 0 < c₀) (hd : 0 ≤ dim) (hη : 0 < η)
    (Λ h U N i : ℕ) (hU : dim * Λ ≤ η * U) (hi : i ≤ h * Λ) :
    C₄ * (2 : ℝ) ^ ((i * (N / h + 1) : ℕ) * dim) * (c₀ * ((2 : ℝ) ^ (-(η * N))) ^ (U + 1)) ≤
      C₄ * c₀ * 2 ^ (dim * (h * Λ : ℕ)) * 2 ^ (-(η * N)) := by
  have h1 : i * (N / h + 1) ≤ Λ * N + h * Λ := by
    calc i * (N / h + 1) ≤ h * Λ * (N / h + 1) := by gcongr
      _ = Λ * (h * (N / h)) + h * Λ := by ring
      _ ≤ _ := by gcongr; exact Nat.mul_div_le N h
  have h2 : ((i * (N / h + 1) : ℕ) : ℝ) ≤ Λ * N + (h * Λ : ℕ) := by exact_mod_cast h1
  have h3 : ((2 : ℝ) ^ (-(η * N))) ^ (U + 1) = 2 ^ (-(η * N) * (U + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; push_cast; rfl
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h4 : (2 : ℝ) ^ ((i * (N / h + 1) : ℕ) * dim) * 2 ^ (-(η * N) * (U + 1)) ≤
      2 ^ (dim * (h * Λ : ℕ)) * 2 ^ (-(η * N)) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have h5 := mul_le_mul_of_nonneg_right h2 hd
    have h6 := mul_le_mul_of_nonneg_right hU hN
    linarith
  rw [h3]
  calc _ = C₄ * c₀ * ((2 : ℝ) ^ ((i * (N / h + 1) : ℕ) * dim) * 2 ^ (-(η * N) * (U + 1))) := by ring
    _ ≤ C₄ * c₀ * (2 ^ (dim * (h * Λ : ℕ)) * 2 ^ (-(η * N))) := by gcongr
    _ = _ := by ring

/-- The exponents in the estimate of one class. -/
private theorem class_real (C₅ c₀ β θ η a' B' : ℝ) (hC₅ : 0 < C₅) (hc₀ : 0 < c₀) (hβ : 0 ≤ β)
    (hη : 0 < η) (j Λ h N : ℕ) (hh : 0 < h) (hβh : β ≤ η * h) (hΛ : (β - θ) / 2 ≤ Λ * a') :
    C₅ * (√(((2 : ℝ) ^ (-(η * N)))⁻¹ ^ 2 * j * (2 : ℝ) ^ (β * (N / h + 1 : ℕ))) *
      (2 : ℝ) ^ (-((β - θ) / 2 * N)) + √B' * (2 : ℝ) ^ (-(a' * (Λ * N : ℕ)))) * c₀ ≤
      C₅ * ((j * 2 ^ β + 1) + √B') * c₀ * 2 ^ (-(3 * η * N)) *
        ((2 : ℝ) ^ (-(η * N))) ^ 2 * 2 ^ (-(((β - θ) / 2 - 7 * η) * N)) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  set D : ℝ := j * 2 ^ β + 1 with hD
  have hj : (0 : ℝ) ≤ j * 2 ^ β := by positivity
  have hD1 : 1 ≤ D := by linarith
  have hρ : ((2 : ℝ) ^ (-(η * N)))⁻¹ = 2 ^ (η * N) := by rw [Real.rpow_neg two_pos.le, inv_inv]
  have h1 : β * ((N / h + 1 : ℕ) : ℝ) ≤ β + η * N := by
    have h2 : ((N / h : ℕ) : ℝ) ≤ N / h := Nat.cast_div_le
    have h3 : β * (N / h : ℝ) ≤ η * N := by
      rw [← mul_div_assoc, div_le_iff₀ hh']
      calc β * N ≤ η * h * N := by gcongr
        _ = _ := by ring
    push_cast
    have h4 : β * ((N / h : ℕ) : ℝ) ≤ β * (N / h : ℝ) := by gcongr
    push_cast at h4
    linarith
  have h5 : √(((2 : ℝ) ^ (-(η * N)))⁻¹ ^ 2 * j * (2 : ℝ) ^ (β * (N / h + 1 : ℕ))) ≤
      D * 2 ^ (2 * η * N) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [hρ]
    calc ((2 : ℝ) ^ (η * N)) ^ 2 * j * (2 : ℝ) ^ (β * (N / h + 1 : ℕ)) ≤
          ((2 : ℝ) ^ (η * N)) ^ 2 * j * (2 : ℝ) ^ (β + η * N) := by
          gcongr
          exact one_le_two
      _ = j * 2 ^ β * ((2 : ℝ) ^ (η * N)) ^ 3 := by rw [Real.rpow_add two_pos]; ring
      _ ≤ D * ((2 : ℝ) ^ (η * N)) ^ 4 := by
          have h6 : (1 : ℝ) ≤ 2 ^ (η * N) := Real.one_le_rpow one_le_two (by positivity)
          have h7 := pow_le_pow_right₀ h6 (show 3 ≤ 4 by norm_num)
          gcongr
          linarith
      _ ≤ D ^ 2 * ((2 : ℝ) ^ (η * N)) ^ 4 := by
          gcongr
          nlinarith
      _ = _ := by
          have h8 : (2 : ℝ) ^ (2 * η * N) = ((2 : ℝ) ^ (η * N)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring
          rw [h8]; ring
  have h9 : (2 : ℝ) ^ (-(a' * (Λ * N : ℕ))) ≤ 2 ^ (2 * η * N) * 2 ^ (-((β - θ) / 2 * N)) := by
    rw [← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have h10 := mul_le_mul_of_nonneg_right hΛ hN
    have h11 : 0 ≤ 2 * η * N := by positivity
    push_cast
    linarith
  have h12 : (2 : ℝ) ^ (-(3 * η * N)) * ((2 : ℝ) ^ (-(η * N))) ^ 2 *
      2 ^ (-(((β - θ) / 2 - 7 * η) * N)) = 2 ^ (2 * η * N) * 2 ^ (-((β - θ) / 2 * N)) := by
    have h13 : ((2 : ℝ) ^ (-(η * N))) ^ 2 = 2 ^ (-(2 * η * N)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring
    rw [h13, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1; ring
  calc _ ≤ C₅ * (D * 2 ^ (2 * η * N) * (2 : ℝ) ^ (-((β - θ) / 2 * N)) +
        √B' * (2 ^ (2 * η * N) * 2 ^ (-((β - θ) / 2 * N)))) * c₀ := by gcongr
    _ = C₅ * (D + √B') * c₀ * (2 ^ (2 * η * N) * 2 ^ (-((β - θ) / 2 * N))) := by ring
    _ = _ := by rw [← h12]; ring

/-- One class of samples, with the bounds of its record. -/
private theorem one_class (b C θ R β s : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (h0 : 0 ≤ θ) (h2 : θ < dm κ)
    (hβ1 : 2 * dm M + θ < β) (hβ2 : β < 2 * dm M + 4 + θ) (hs : 2 * dm M + θ < s) :
    ∃ C₅ : ℝ, 0 < C₅ ∧ ∀ ω : Measure (M → κ → ℝ), IsFiniteMeasure ω → ω (closedBall 0 b)ᶜ = 0 →
      Growth ω (dm M * dm κ - θ) C → ∀ σ : Kernel (M → κ → ℝ) (κ ⊕ M → ℝ), IsFiniteKernel σ →
      (∀ A, σ A univ ≤ 1) → (∀ A, σ A (closedBall 0 R)ᶜ = 0) →
      (∀ ρ : Measure (κ ⊕ M → ℝ), IsFiniteMeasure ρ → ρ ≤ ω.bind σ →
        ∀ᵐ A ∂ω, Tendsto (fun N : ℕ ↦ pair N A (σ A) ρ) atTop (𝓝 0)) →
      ∀ (c₀ B' : ℝ), 0 < c₀ → 0 ≤ B' → ω univ ≤ ENNReal.ofReal c₀ → Growth (ω.bind σ) s B' →
      ∀ (S : Set ((M → κ → ℝ) × (κ ⊕ M → ℝ))), MeasurableSet S → ∀ (j : ℕ),
      (∀ q ∈ S, ∀ n : ℕ, (ω.bind σ) (cube n q.2) * ((σ q.1).map (PA q.1)) (cube n (PA q.1 q.2)) ≤
        ENNReal.ofReal (j * (2 : ℝ) ^ (-(β * n)))) →
      ∀ (ρ : ℝ), 0 < ρ → ∀ (g H N : ℕ), 0 < g → ∀ (t t' : ℕ → ℕ),
      (∀ l ≤ H, ∀ q ∈ S, (ENNReal.ofReal (c₀ * ρ ^ (t (l / g) + 1)) ≤ (ω.bind σ) (cube (l / g * g) q.2) ∧
        (ω.bind σ) (cube (l / g * g) q.2) ≤ ENNReal.ofReal (c₀ * ρ ^ t (l / g))) ∧
        (ENNReal.ofReal (c₀ * ρ ^ (t' (l / g) + 1)) ≤
          ((σ q.1).map (PA q.1)) (cube (l / g * g) (PA q.1 q.2)) ∧
        ((σ q.1).map (PA q.1)) (cube (l / g * g) (PA q.1 q.2)) ≤
          ENNReal.ofReal (c₀ * ρ ^ t' (l / g)))) →
      ∀ T : ℝ, 0 < T →
      (ω ⊗ₘ σ) (S ∩ {q | ENNReal.ofReal T * σ q.1 (cube N q.2) <
        (ω.bind σ) (cube N q.2) * ((σ q.1).map (PA q.1)) (cube N (PA q.1 q.2))}) ≤
        ENNReal.ofReal ρ * ω univ + ENNReal.ofReal ρ * ω univ + ENNReal.ofReal
          (C₅ * (√(ρ⁻¹ ^ 2 * j * (2 : ℝ) ^ (β * g)) * (2 : ℝ) ^ (-((β - θ) / 2 * N)) +
            √B' * (2 : ℝ) ^ (-(((s - θ) / 2 - dm M) * H))) * c₀ / (ρ ^ 2 * T)) := by
  obtain ⟨C₅, hC₅, hcl⟩ := class_energy (M := M) (κ := κ) b C θ R β s hb hC h0 h2 hβ1 hβ2 hs
  refine ⟨C₅, hC₅, ?_⟩
  intro ω hω hbox hg σ hσf hσ1 hσR hZ c₀ B' hc₀ hB' hωc hμg S hS j hj ρ hρ g H N hg0 t t' hrec T hT
  have hm0 : 0 ≤ dm M := Nat.cast_nonneg _
  have hβ0 : 0 ≤ β := by linarith
  rcases S.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · rw [empty_inter, measure_empty]; exact bot_le
  obtain ⟨σ', hσ'⟩ := exists_kernel_restrict σ S hS
  have hle : ∀ A, σ' A ≤ σ A := fun A ↦ by rw [hσ']; exact Measure.restrict_le_self
  have hσ1' : ∀ A, σ' A univ ≤ 1 := fun A ↦ (hle A univ).trans (hσ1 A)
  have hμ'f : IsFiniteMeasure (ω.bind σ') :=
    ⟨(bind_univ_le ω σ' hσ1').trans_lt (measure_lt_top _ _)⟩
  have hμle := bind_le ω σ σ' hle
  let Q : ℕ → ℝ≥0∞ := fun l ↦ if l ≤ H then ENNReal.ofReal (c₀ * ρ ^ t (l / g)) else
    ENNReal.ofReal (B' * (2 : ℝ) ^ (-(s * l)))
  let P : ℕ → ℝ≥0∞ := fun l ↦ if l ≤ H then ENNReal.ofReal (c₀ * ρ ^ t' (l / g)) else 1
  have hbd : ∀ l ≤ H, (∀ y, (ω.bind σ') (cube l y) ≤ ENNReal.ofReal (c₀ * ρ ^ t (l / g))) ∧
      ∀ A y, ((σ' A).map (PA A)) (cube l y) ≤ ENNReal.ofReal (c₀ * ρ ^ t' (l / g)) := fun l hl ↦
    class_masses ω σ σ' hσ1 S hσ' hS (l / g * g) l (Nat.div_mul_le_self l g) _ _
      (fun q hq ↦ (hrec l hl q hq).1.2) (fun q hq ↦ (hrec l hl q hq).2.2)
  have hJ := hcl ω hω hbox hg σ σ' hσ1 hσR hle (hZ _ hμ'f hμle) P Q H
    (ρ⁻¹ ^ 2 * j * (2 : ℝ) ^ (β * g)) B' (by positivity) hB' (fun l y ↦ ?_)
    (ae_of_all _ fun A l y ↦ ?_) (fun l hl ↦ ?_) (fun l hl ↦ ?_) N
  · have hJ' := hJ.trans (mul_le_mul_right hωc _)
    rw [← ENNReal.ofReal_mul (by positivity)] at hJ'
    refine (bad_class ω σ σ' hσ1 S hS hσ' N (ENNReal.ofReal ρ) (ENNReal.ofReal T) _
      (ENNReal.ofReal_pos.2 hρ).ne' ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.2 hT).ne'
      ENNReal.ofReal_ne_top hJ').trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_pow hρ.le, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_div_of_pos (by positivity)]
  · by_cases hl : l ≤ H
    · simp only [Q, if_pos hl]; exact (hbd l hl).1 y
    · simp only [Q, if_neg hl]
      exact (hμle _).trans (cube_mass _ s B' hμg l y)
  · by_cases hl : l ≤ H
    · simp only [P, if_pos hl]; exact (hbd l hl).2 A y
    · simp only [P, if_neg hl]
      refine (measure_mono (subset_univ _)).trans ?_
      rw [Measure.map_apply (continuous_PA A).measurable MeasurableSet.univ, preimage_univ]
      exact hσ1' A
  · simp only [P, Q, if_pos hl]
    exact rec_product c₀ ρ j β hc₀ hρ hβ0 (Nat.cast_nonneg _) g l _ _ hg0 _ _
      (hrec l hl q₀ hq₀).1.1 (hrec l hl q₀ hq₀).2.1 (hj q₀ hq₀ _)
  · simp only [P, Q, if_neg (not_le.2 hl), mul_one]
    exact le_rfl

/-- The samples with a bounded product at all scales and a large product at the scale `N`. -/
private theorem bad_samples (b C θ R β s : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (h0 : 0 ≤ θ)
    (h2 : θ < dm κ) (hβ1 : 2 * dm M + θ < β) (hβ2 : β < 2 * dm M + 4 + θ) (hs : 2 * dm M + θ < s)
    (ω : Measure (M → κ → ℝ)) [IsFiniteMeasure ω] (hbox : ω (closedBall 0 b)ᶜ = 0)
    (hg : Growth ω (dm M * dm κ - θ) C) (σ : Kernel (M → κ → ℝ) (κ ⊕ M → ℝ)) [IsFiniteKernel σ]
    (hσ1 : ∀ A, σ A univ ≤ 1) (hσR : ∀ A, σ A (closedBall 0 R)ᶜ = 0)
    (hZ : ∀ ρ : Measure (κ ⊕ M → ℝ), IsFiniteMeasure ρ → ρ ≤ ω.bind σ →
      ∀ᵐ A ∂ω, Tendsto (fun N : ℕ ↦ pair N A (σ A) ρ) atTop (𝓝 0))
    (c₀ B' : ℝ) (hc1 : 1 ≤ c₀) (hB' : 0 ≤ B') (hωc : ω univ ≤ ENNReal.ofReal c₀)
    (hμg : Growth (ω.bind σ) s B') (η : ℝ) (hη : 0 < η) (j : ℕ) :
    ∃ C₆ : ℝ, 0 < C₆ ∧ ∀ N : ℕ, (ω ⊗ₘ σ)
      ({q | ∀ n : ℕ, (ω.bind σ) (cube n q.2) * ((σ q.1).map (PA q.1)) (cube n (PA q.1 q.2)) ≤
          ENNReal.ofReal (j * (2 : ℝ) ^ (-(β * n)))} ∩
        {q | ENNReal.ofReal ((2 : ℝ) ^ (-(((β - θ) / 2 - 7 * η) * N))) * σ q.1 (cube N q.2) <
          (ω.bind σ) (cube N q.2) * ((σ q.1).map (PA q.1)) (cube N (PA q.1 q.2))}) ≤
      ENNReal.ofReal (C₆ * 2 ^ (-(η * N))) := by
  have hm0 : 0 ≤ dm M := Nat.cast_nonneg _
  have hdim : 0 ≤ dm (κ ⊕ M) := Nat.cast_nonneg _
  have hβ0 : 0 ≤ β := by linarith
  have hc₀ : 0 < c₀ := by linarith
  have ha' : 0 < (s - θ) / 2 - dm M := by linarith
  obtain ⟨C₅, hC₅, hone⟩ := one_class (M := M) (κ := κ) b C θ R β s hb hC h0 h2 hβ1 hβ2 hs
  obtain ⟨C₄, hC₄, hlight⟩ := light_samples (M := M) (κ := κ) b R hb
  obtain ⟨Λ, hΛ⟩ := exists_nat_ge ((β - θ) / 2 / ((s - θ) / 2 - dm M))
  rw [div_le_iff₀ ha'] at hΛ
  obtain ⟨h', hh'⟩ := exists_nat_ge (β / η)
  set h : ℕ := h' + 1 with hh
  have hβh : β ≤ η * h := by
    rw [div_le_iff₀ hη] at hh'
    rw [hh]; push_cast; nlinarith
  obtain ⟨U, hU⟩ := exists_nat_ge (dm (κ ⊕ M) * Λ / η)
  rw [div_le_iff₀ hη, mul_comm (U : ℝ)] at hU
  set K : ℕ := h * Λ with hK
  set X₀ : ℝ := C₄ * c₀ * 2 ^ (dm (κ ⊕ M) * (h * Λ : ℕ)) with hX₀
  set Z₀ : ℝ := C₅ * ((j * 2 ^ β + 1) + √B') * c₀ with hZ₀
  set nr : ℕ := Fintype.card (Fin (K + 1) → Fin (U + 1) × Fin (U + 1)) with hnr
  refine ⟨(K + 1) * (X₀ * c₀) + (K + 1) * (X₀ * c₀) + nr * (2 * c₀ + Z₀), by positivity, fun N ↦ ?_⟩
  set ρ : ℝ := (2 : ℝ) ^ (-(η * N)) with hρd
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two
    (neg_nonpos.2 (by positivity))
  set T : ℝ := (2 : ℝ) ^ (-(((β - θ) / 2 - 7 * η) * N)) with hT
  have hT0 : 0 < T := by positivity
  let c : ℕ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (c₀ * ρ ^ t)
  let q : ℕ → (M → κ → ℝ) × (κ ⊕ M → ℝ) → ℝ≥0∞ := fun n y ↦ (ω.bind σ) (cube n y.2)
  let p : ℕ → (M → κ → ℝ) × (κ ⊕ M → ℝ) → ℝ≥0∞ := fun n y ↦
    ((σ y.1).map (PA y.1)) (cube n (PA y.1 y.2))
  have hqm : ∀ n, Measurable (q n) := fun n ↦ (measurable_cubeMass _ n).comp measurable_snd
  have hpm : ∀ n, Measurable (p n) := fun n ↦ measurable_projMass σ n
  have hc0 : c 0 = ENNReal.ofReal c₀ := by simp [c]
  have hq0 : ∀ n y, q n y ≤ c 0 := fun n y ↦ by
    rw [hc0]
    exact (measure_mono (subset_univ _)).trans ((bind_univ_le ω σ hσ1).trans hωc)
  have hp0 : ∀ n y, p n y ≤ c 0 := fun n y ↦ by
    rw [hc0]
    refine (measure_mono (subset_univ _)).trans ?_
    rw [Measure.map_apply (continuous_PA y.1).measurable MeasurableSet.univ, preimage_univ]
    refine (hσ1 y.1).trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hc1
  let S : Set ((M → κ → ℝ) × (κ ⊕ M → ℝ)) :=
    {y | ∀ n : ℕ, q n y * p n y ≤ ENNReal.ofReal (j * (2 : ℝ) ^ (-(β * n)))}
  have hS : MeasurableSet S := by
    have h3 : S = ⋂ n : ℕ, {y | q n y * p n y ≤ ENNReal.ofReal (j * (2 : ℝ) ^ (-(β * n)))} := by
      ext y; simp only [S, mem_iInter, mem_ofPred_eq]
    rw [h3]
    exact MeasurableSet.iInter fun n ↦ measurableSet_le ((hqm n).mul (hpm n)) measurable_const
  have hXr : ∀ i : Fin (K + 1), ENNReal.ofReal (C₄ * 2 ^ ((i * (N / h + 1) : ℕ) * dm (κ ⊕ M))) *
      c (U + 1) ≤ ENNReal.ofReal (X₀ * ρ) := fun i ↦ by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (omit_real C₄ c₀ (dm (κ ⊕ M)) η hC₄ hc₀ hdim hη Λ h U N i hU (Nat.lt_succ_iff.1 i.2))
  have hXc : ENNReal.ofReal (X₀ * ρ) ≤ ENNReal.ofReal (X₀ * c₀ * ρ) :=
    ENNReal.ofReal_le_ofReal (by
      have : X₀ * 1 ≤ X₀ * c₀ := by gcongr
      rw [mul_one] at this
      gcongr)
  have hcov := cover_records (ω ⊗ₘ σ) c q p S (N / h + 1) K U hq0 hp0
    (ENNReal.ofReal (X₀ * c₀ * ρ)) (ENNReal.ofReal ((2 * c₀ + Z₀) * ρ))
    (fun i ↦ ((hlight ω inferInstance hbox σ inferInstance hσ1 hσR _ _).1.trans (hXr i)).trans hXc)
    (fun i ↦ ?_)
    {y | ENNReal.ofReal T * σ y.1 (cube N y.2) < q N y * p N y} (fun r ↦ ?_)
  · refine hcov.trans (le_of_eq ?_)
    have e1 : ((K : ℝ≥0∞) + 1) = ENNReal.ofReal (K + 1) := by
      rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
    rw [e1, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  · refine (hlight ω inferInstance hbox σ inferInstance hσ1 hσR _ _).2.trans ?_
    refine (mul_le_mul' (hXr i) hωc).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  · let t : ℕ → ℕ := fun i ↦ if hi : i < K + 1 then (r ⟨i, hi⟩).1 else 0
    let t' : ℕ → ℕ := fun i ↦ if hi : i < K + 1 then (r ⟨i, hi⟩).2 else 0
    have hSr := measurable_recSet c q p S hS hqm hpm (N / h + 1) r
    have hΛN : Λ * N ≤ K * (N / h + 1) := by
      have h4 := Nat.lt_mul_div_succ N (show 0 < h by omega)
      calc Λ * N ≤ Λ * (h * (N / h + 1)) := by gcongr
        _ = _ := by rw [hK]; ring
    have hbad := hone ω inferInstance hbox hg σ inferInstance hσ1 hσR hZ c₀ B' hc₀ hB' hωc hμg
      (recSet c q p S (N / h + 1) r) hSr j (fun y hy ↦ hy.1) ρ hρ (N / h + 1) (Λ * N) N
      (Nat.succ_pos _) t t' (fun l hl y hy ↦ ?_) T hT0
    · refine hbad.trans ?_
      have h5 := class_real C₅ c₀ β θ η ((s - θ) / 2 - dm M) B' hC₅ hc₀ hβ0 hη j Λ h N (by omega)
        hβh hΛ
      have h6 : C₅ * (√(ρ⁻¹ ^ 2 * j * (2 : ℝ) ^ (β * (N / h + 1 : ℕ))) *
          (2 : ℝ) ^ (-((β - θ) / 2 * N)) + √B' * (2 : ℝ) ^ (-(((s - θ) / 2 - dm M) * (Λ * N : ℕ)))) *
            c₀ / (ρ ^ 2 * T) ≤ Z₀ * ρ := by
        rw [div_le_iff₀ (by positivity)]
        refine h5.trans ?_
        have h7 : (2 : ℝ) ^ (-(3 * η * N)) ≤ ρ := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have : 0 ≤ η * N := by positivity
          linarith
        calc _ ≤ C₅ * ((j * 2 ^ β + 1) + √B') * c₀ * ρ * ρ ^ 2 * T := by gcongr
          _ = _ := by rw [hZ₀]; ring
      calc _ ≤ ENNReal.ofReal ρ * ENNReal.ofReal c₀ + ENNReal.ofReal ρ * ENNReal.ofReal c₀ +
            ENNReal.ofReal (Z₀ * ρ) := by
            exact add_le_add (add_le_add (mul_le_mul_right hωc _) (mul_le_mul_right hωc _))
              (ENNReal.ofReal_le_ofReal h6)
        _ = _ := by
            rw [← ENNReal.ofReal_mul hρ.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    · have hi : l / (N / h + 1) < K + 1 := by
        refine Nat.lt_succ_of_le (Nat.div_le_of_le_mul ?_)
        rw [mul_comm]; exact hl.trans hΛN
      have h8 := mem_iInter.1 hy.2 ⟨l / (N / h + 1), hi⟩
      simp only [t, t', dif_pos hi]
      exact h8

/-- The product of the masses at the scale `N` is at most `2^(-β N)` for large `N`. -/
private def Decay (ω : Measure (M → κ → ℝ)) (σ : Kernel (M → κ → ℝ) (κ ⊕ M → ℝ)) (β : ℝ) : Prop :=
  ∀ᵐ A ∂ω, ∀ᵐ x ∂σ A, ∀ᶠ N : ℕ in atTop,
    (ω.bind σ) (cube N x) * (σ A).map (PA A) (cube N (PA A x)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(β * N)))

private theorem Decay.mono {ω : Measure (M → κ → ℝ)} {σ : Kernel (M → κ → ℝ) (κ ⊕ M → ℝ)}
    {β β' : ℝ} (h : Decay ω σ β) (hβ : β' ≤ β) : Decay ω σ β' := by
  filter_upwards [h] with A hA
  filter_upwards [hA] with x hx
  filter_upwards [hx] with N hN
  refine hN.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two ?_))
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  nlinarith

/-- The first exponent. -/
private theorem decay_start (ω : Measure (M → κ → ℝ)) (σ : Kernel (M → κ → ℝ) (κ ⊕ M → ℝ))
    (hσ1 : ∀ A, σ A univ ≤ 1) (s B' : ℝ) (hμg : Growth (ω.bind σ) s B') (β : ℝ) (hβ : β < s) :
    Decay ω σ β := by
  refine ae_of_all _ fun A ↦ ae_of_all _ fun x ↦ ?_
  filter_upwards [eventually_le_rpow |B'| (s - β) (by linarith)] with N hN
  have h1 : (σ A).map (PA A) (cube N (PA A x)) ≤ 1 := by
    refine (measure_mono (subset_univ _)).trans ?_
    rw [Measure.map_apply (continuous_PA A).measurable MeasurableSet.univ, preimage_univ]
    exact hσ1 A
  refine (mul_le_mul' (cube_mass _ s B' hμg N x) h1).trans ?_
  rw [mul_one]
  refine ENNReal.ofReal_le_ofReal ?_
  calc B' * (2 : ℝ) ^ (-(s * N)) ≤ 2 ^ ((s - β) * N) * 2 ^ (-(s * N)) := by
        gcongr; exact (le_abs_self _).trans hN
    _ = _ := by rw [← Real.rpow_add two_pos]; congr 1; ring

/-- Every sample with decay has a bounded product at all scales. -/
private theorem exists_bound (f : ℕ → ℝ≥0∞) (c₀ β : ℝ) (hc₀ : 0 < c₀) (hβ : 0 ≤ β)
    (hf : ∀ n, f n ≤ ENNReal.ofReal c₀)
    (h : ∀ᶠ N : ℕ in atTop, f N ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(β * N)))) :
    ∃ j : ℕ, ∀ n : ℕ, f n ≤ ENNReal.ofReal (j * (2 : ℝ) ^ (-(β * n))) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  obtain ⟨j, hj⟩ := exists_nat_ge (c₀ * 2 ^ (β * N₀) + 1)
  have h1 : 0 < c₀ * (2 : ℝ) ^ (β * N₀) := by positivity
  refine ⟨j, fun n ↦ ?_⟩
  rcases le_total N₀ n with hn | hn
  · refine (hN₀ n hn).trans (ENNReal.ofReal_le_ofReal ?_)
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  · refine (hf n).trans (ENNReal.ofReal_le_ofReal ?_)
    have hn' : (n : ℝ) ≤ N₀ := by exact_mod_cast hn
    have h2 : (2 : ℝ) ^ (β * n) ≤ 2 ^ (β * N₀) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by gcongr)
    calc c₀ = c₀ * 2 ^ (β * n) * 2 ^ (-(β * n)) := by
          rw [mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ c₀ * 2 ^ (β * N₀) * 2 ^ (-(β * n)) := by gcongr
      _ ≤ _ := by gcongr; linarith

/-- The main step: a decay improves itself. -/
private theorem decay_step (b C θ R β s Cσ : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (h0 : 0 ≤ θ)
    (h2 : θ < dm κ) (hβ1 : 2 * dm M + θ < β) (hβ2 : β < 2 * dm M + 4 + θ) (hs : 2 * dm M + θ < s)
    (hCσ : 0 ≤ Cσ)
    (ω : Measure (M → κ → ℝ)) [IsFiniteMeasure ω] (hbox : ω (closedBall 0 b)ᶜ = 0)
    (hg : Growth ω (dm M * dm κ - θ) C) (σ : Kernel (M → κ → ℝ) (κ ⊕ M → ℝ)) [IsFiniteKernel σ]
    (hσ1 : ∀ A, σ A univ ≤ 1) (hσR : ∀ A, σ A (closedBall 0 R)ᶜ = 0)
    (hσs : ∀ A, Growth (σ A) s Cσ)
    (hZ : ∀ ρ : Measure (κ ⊕ M → ℝ), IsFiniteMeasure ρ → ρ ≤ ω.bind σ →
      ∀ᵐ A ∂ω, Tendsto (fun N : ℕ ↦ pair N A (σ A) ρ) atTop (𝓝 0))
    (c₀ : ℝ) (hc1 : 1 ≤ c₀) (hωc : ω univ ≤ ENNReal.ofReal c₀)
    (hD : Decay ω σ β) (β₁ : ℝ) (hβ₁ : β₁ < s + (β - θ) / 2) : Decay ω σ β₁ := by
  have hm0 : 0 ≤ dm M := Nat.cast_nonneg _
  have hc₀ : 0 < c₀ := by linarith
  set η : ℝ := (s + (β - θ) / 2 - β₁) / 8 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hBC : ∀ j : ℕ, ∀ᵐ A ∂ω, ∀ᵐ x ∂σ A, ∀ᶠ N : ℕ in atTop, (A, x) ∉
      ({q | ∀ n : ℕ, (ω.bind σ) (cube n q.2) * ((σ q.1).map (PA q.1)) (cube n (PA q.1 q.2)) ≤
          ENNReal.ofReal (j * (2 : ℝ) ^ (-(β * n)))} ∩
        {q | ENNReal.ofReal ((2 : ℝ) ^ (-(((β - θ) / 2 - 7 * η) * N))) * σ q.1 (cube N q.2) <
          (ω.bind σ) (cube N q.2) * ((σ q.1).map (PA q.1)) (cube N (PA q.1 q.2))}) := by
    intro j
    obtain ⟨C₆, hC₆, h3⟩ := bad_samples b C θ R β s hb hC h0 h2 hβ1 hβ2 hs ω hbox hg σ hσ1 hσR hZ c₀
      (Cσ * c₀) hc1 (by positivity) hωc (growth_bind ω σ s Cσ c₀ hCσ hωc hσs) η hη0 j
    refine Measure.ae_ae_of_ae_compProd (ae_eventually_notMem ?_)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h3)
    have hr0 : (0 : ℝ) < 2 ^ (-η) := by positivity
    have hsum := (summable_geometric_of_lt_one hr0.le
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith : -η < 0))).mul_left C₆
    have h4 : ∀ N : ℕ, C₆ * (2 : ℝ) ^ (-(η * N)) = C₆ * ((2 : ℝ) ^ (-η)) ^ N := fun N ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, neg_mul]
    simp only [h4]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun N ↦ by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [hD, ae_all_iff.2 hBC] with A hA1 hA2
  filter_upwards [hA1, ae_all_iff.2 hA2] with x hx1 hx2
  obtain ⟨j, hj⟩ := exists_bound (fun n : ℕ ↦ (ω.bind σ) (cube n x) *
    ((σ A).map (PA A)) (cube n (PA A x))) c₀ β hc₀ (by linarith) (fun n ↦ by
      have h5 : ((σ A).map (PA A)) (cube n (PA A x)) ≤ 1 := by
        refine (measure_mono (subset_univ _)).trans ?_
        rw [Measure.map_apply (continuous_PA A).measurable MeasurableSet.univ, preimage_univ]
        exact hσ1 A
      refine (mul_le_mul' ((measure_mono (subset_univ _)).trans
        ((bind_univ_le ω σ hσ1).trans hωc)) h5).trans (mul_one _).le) hx1
  filter_upwards [hx2 j, eventually_le_rpow Cσ η hη0] with N hN1 hN2
  have h6 : (ω.bind σ) (cube N x) * ((σ A).map (PA A)) (cube N (PA A x)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(((β - θ) / 2 - 7 * η) * N))) * σ A (cube N x) := by
    by_contra h7
    exact hN1 ⟨hj, not_le.1 h7⟩
  refine h6.trans ((mul_le_mul_right (cube_mass _ s Cσ (hσs A) N x) _).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ (2 : ℝ) ^ (-(((β - θ) / 2 - 7 * η) * N)) * (2 ^ (η * N) * 2 ^ (-(s * N))) := by gcongr
    _ = _ := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1
        rw [hη]; ring

theorem exponent (b C θ s R Cσ : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (hCσ : 0 ≤ Cσ) (h0 : 0 ≤ θ)
    (h2 : θ < dm κ) (hs : 2 * dm M + θ < s)
    (ω : Measure (M → κ → ℝ)) [IsFiniteMeasure ω] (hbox : ω (closedBall 0 b)ᶜ = 0)
    (hgr : Growth ω (dm M * dm κ - θ) C)
    (σ : Kernel (M → κ → ℝ) (κ ⊕ M → ℝ)) (hσ1 : ∀ A, σ A univ ≤ 1)
    (hσR : ∀ A, σ A (closedBall 0 R)ᶜ = 0) (hσs : ∀ A, Growth (σ A) s Cσ)
    (hZ : ∀ ρ : Measure (κ ⊕ M → ℝ), IsFiniteMeasure ρ → ρ ≤ ω.bind σ →
      ∀ᵐ A ∂ω, Tendsto (fun N : ℕ ↦ pair N A (σ A) ρ) atTop (𝓝 0))
    (β : ℝ) (hβ1 : β < 2 * s - θ) (hβ2 : β < s + dm M + 2) :
    ∀ᵐ A ∂ω, ∀ᵐ x ∂σ A, ∀ᶠ N : ℕ in atTop,
      (ω.bind σ) (cube N x) * (σ A).map (PA A) (cube N (PA A x)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(β * N))) := by
  have hσf : IsFiniteKernel σ := ⟨⟨1, ENNReal.one_lt_top, hσ1⟩⟩
  have hm0 : 0 ≤ dm M := Nat.cast_nonneg _
  set c₀ : ℝ := (ω univ).toReal + 1 with hc₀
  have hc1 : 1 ≤ c₀ := by have : 0 ≤ (ω univ).toReal := ENNReal.toReal_nonneg; linarith
  have hωc : ω univ ≤ ENNReal.ofReal c₀ := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ω univ)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hμg := growth_bind ω σ s Cσ c₀ hCσ hωc hσs
  change Decay ω σ β
  rcases lt_or_ge β s with hβs | hβs
  · exact decay_start ω σ hσ1 s (Cσ * c₀) hμg β hβs
  obtain ⟨b₀, hb1, hb2⟩ := exists_between hs
  set δ : ℝ := min (min ((2 * s - θ - β) / 4) ((s + dm M + 2 - β) / 2)) 1 with hδ
  have hδ0 : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) one_pos
  have hδ1 : δ ≤ (2 * s - θ - β) / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ (s + dm M + 2 - β) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ 1 := min_le_right _ _
  have hind : ∀ n : ℕ, Decay ω σ (min (b₀ + n * δ) β) := by
    intro n
    induction n with
    | zero =>
      refine (decay_start ω σ hσ1 s (Cσ * c₀) hμg b₀ hb2).mono ?_
      simp
    | succ n ih =>
      set b₁ : ℝ := min (b₀ + n * δ) β with hb₁
      have hn : (0 : ℝ) ≤ n * δ := by positivity
      have h1 : b₀ ≤ b₁ := le_min (by linarith) (by linarith)
      have h3 : b₁ ≤ β := min_le_right _ _
      have h4 : min (b₀ + (n + 1 : ℕ) * δ) β ≤ b₁ + δ := by
        push_cast
        rcases min_cases (b₀ + n * δ) β with ⟨h5, -⟩ | ⟨h5, -⟩
        · rw [hb₁, h5]; exact (min_le_left _ _).trans (by linarith)
        · rw [hb₁, h5]; exact (min_le_right _ _).trans (by linarith)
      have h5 : min (b₀ + (n + 1 : ℕ) * δ) β ≤ β := min_le_right _ _
      have hD := ih.mono (min_le_left b₁ (2 * dm M + 4 + θ - δ))
      refine decay_step b C θ R (min b₁ (2 * dm M + 4 + θ - δ)) s Cσ hb hC h0 h2
        (lt_min (by linarith) (by linarith)) ((min_le_right _ _).trans_lt (by linarith)) hs hCσ ω
        hbox hgr σ hσ1 hσR hσs hZ c₀ hc1 hωc hD _ ?_
      rcases min_cases b₁ (2 * dm M + 4 + θ - δ) with ⟨h6, -⟩ | ⟨h6, -⟩
      · rw [h6]; linarith
      · rw [h6]; linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((β - b₀) / δ)
  rw [div_le_iff₀ hδ0] at hn
  have h7 := hind n
  rwa [min_eq_right (by linarith)] at h7

end NullSec
