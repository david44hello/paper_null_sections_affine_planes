-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Fourier
public import NullSections.Strip

/-!
# Fourier averages over graphs

The Fourier transform of a measure on a bounded set is nearly constant on unit balls. So its square may be integrated over graphs.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

/-- A smooth cutoff that is one on a ball. -/
theorem exists_cutoff (R : ℝ) : ∃ χ : (ι → ℝ) → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧
    HasCompactSupport χ ∧ ∀ x ∈ closedBall (0 : ι → ℝ) R, χ x = 1 := by
  let f : ContDiffBump (0 : ι → ℝ) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  refine ⟨fun x ↦ (f x : ℂ), Complex.ofRealCLM.contDiff.comp f.contDiff,
    f.hasCompactSupport.comp_left (g := Complex.ofReal) rfl, fun x hx ↦ ?_⟩
  have h1 : f x = 1 := f.one_of_mem_closedBall
    (closedBall_subset_closedBall ((le_abs_self R).trans (by linarith)) hx)
  simp [h1]

private theorem norm_char' (c : ℝ) : ‖Complex.exp ((c : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I c

/-- The integral of an inverse transform against a finite measure. -/
theorem integral_inverse (ν : Measure (ι → ℝ)) [IsFiniteMeasure ν] (Φ : (ι → ℝ) → ℂ)
    (hΦ : Integrable Φ) (ξ₀ : ι → ℝ) :
    ∫ x, (∫ η, Φ η * Complex.exp (((2 * Real.pi * ∑ j, x j * η j : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (((-(2 * Real.pi * ∑ j, x j * ξ₀ j) : ℝ) : ℂ) * Complex.I) ∂ν =
      ∫ η, Φ η * ft ν (ξ₀ - η) := by
  let F : (ι → ℝ) → (ι → ℝ) → ℂ := fun x η ↦ Φ η *
    Complex.exp (((-(2 * Real.pi * ∑ j, x j * (ξ₀ - η) j) : ℝ) : ℂ) * Complex.I)
  have h1 : ∀ x, (∫ η, Φ η * Complex.exp (((2 * Real.pi * ∑ j, x j * η j : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (((-(2 * Real.pi * ∑ j, x j * ξ₀ j) : ℝ) : ℂ) * Complex.I) = ∫ η, F x η := by
    intro x
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    simp only [F]
    rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    congr 4
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  have hc : Continuous fun p : (ι → ℝ) × (ι → ℝ) ↦
      Complex.exp (((-(2 * Real.pi * ∑ j, p.1 j * (ξ₀ - p.2) j) : ℝ) : ℂ) * Complex.I) := by
    simp only [Pi.sub_apply]; fun_prop
  have hint : Integrable (Function.uncurry F) (ν.prod volume) := by
    refine Integrable.mono' (hΦ.norm.comp_snd ν)
      (hΦ.aestronglyMeasurable.comp_snd.mul hc.aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
    simp only [Function.uncurry, F, norm_mul, norm_char', mul_one, le_refl]
  simp only [h1]
  rw [integral_integral_swap hint]
  exact integral_congr_ae (ae_of_all _ fun η ↦ integral_const_mul _ _)

private theorem weight_finite (p : ℕ) (hp : Fintype.card ι < p) :
    ∫⁻ η : ι → ℝ, ENNReal.ofReal ((1 + ‖η‖) ^ (-(p : ℝ))) ≠ ∞ := by
  have h1 : Integrable fun η : ι → ℝ ↦ (1 + ‖η‖) ^ (-(p : ℝ)) :=
    integrable_one_add_norm (by rw [Module.finrank_fintype_fun_eq_card]; exact_mod_cast hp)
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun η ↦ by positivity)).1 h1.2 |>.ne

theorem ft_sq_le_smooth (R : ℝ) (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Measure (ι → ℝ), IsFiniteMeasure ρ → ρ (closedBall 0 R)ᶜ = 0 →
      ∀ ξ₀, ‖ft ρ ξ₀‖ₑ ^ 2 ≤ ENNReal.ofReal C *
        ∫⁻ ξ, ‖ft ρ ξ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ξ - ξ₀‖) ^ (-(l : ℝ))) := by
  obtain ⟨χ, hs, hc, h1⟩ := exists_cutoff (ι := ι) R
  obtain ⟨Φ, hΦc, hΦd, -, hΦ⟩ := bump_fourier χ hs hc
  set n : ℕ := Fintype.card ι + 1 with hn
  obtain ⟨C, hC, hdec⟩ := hΦd (l + n)
  have hΦi : Integrable Φ := integrable_of_decay hΦc (by omega) hdec
  set J : ℝ≥0∞ := ∫⁻ η : ι → ℝ, ENNReal.ofReal ((1 + ‖η‖) ^ (-(n : ℝ))) with hJ
  have hJfin : J ≠ ∞ := weight_finite n (by omega)
  refine ⟨C ^ 2 * (J.toReal + 1), by positivity, fun ρ _ hρ ξ₀ ↦ ?_⟩
  have hft : ft ρ ξ₀ = ∫ η, Φ η * ft ρ (ξ₀ - η) := by
    rw [← integral_inverse ρ Φ hΦi ξ₀, ft]
    refine integral_congr_ae ?_
    have h2 : ∀ᵐ x ∂ρ, x ∈ closedBall (0 : ι → ℝ) R := by
      rw [ae_iff]; exact hρ
    filter_upwards [h2] with x hx
    rw [← hΦ x, h1 x hx, one_mul]
  let w : (ι → ℝ) → ℝ≥0∞ := fun η ↦ ENNReal.ofReal ((1 + ‖η‖) ^ (-(n : ℝ)))
  let v : (ι → ℝ) → ℝ≥0∞ := fun η ↦ ENNReal.ofReal ((1 + ‖η‖) ^ (-(l : ℝ)))
  have hw : Measurable w := by
    have : Measurable fun η : ι → ℝ ↦ (1 + ‖η‖) ^ (-(n : ℝ)) := by fun_prop
    exact this.ennreal_ofReal
  have hv : Measurable v := by
    have : Measurable fun η : ι → ℝ ↦ (1 + ‖η‖) ^ (-(l : ℝ)) := by fun_prop
    exact this.ennreal_ofReal
  have hle1 : ∀ (p : ℕ) (η : ι → ℝ), ENNReal.ofReal ((1 + ‖η‖) ^ (-(p : ℝ))) ^ 2 ≤
      ENNReal.ofReal ((1 + ‖η‖) ^ (-(p : ℝ))) := fun p η ↦ by
    have h3 : ENNReal.ofReal ((1 + ‖η‖) ^ (-(p : ℝ))) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos
        (le_add_of_nonneg_right (norm_nonneg _)) (by simp))
    calc _ = ENNReal.ofReal ((1 + ‖η‖) ^ (-(p : ℝ))) * ENNReal.ofReal ((1 + ‖η‖) ^ (-(p : ℝ))) :=
          sq _
      _ ≤ _ * 1 := by gcongr
      _ = _ := mul_one _
  have hm : Measurable fun η ↦ ‖ft ρ (ξ₀ - η)‖ₑ :=
    ((continuous_ft ρ).comp (continuous_const.sub continuous_id)).measurable.enorm
  have hb : ‖ft ρ ξ₀‖ₑ ≤ ENNReal.ofReal C * ∫⁻ η, w η * (v η * ‖ft ρ (ξ₀ - η)‖ₑ) := by
    have hwv : Measurable fun η ↦ w η * (v η * ‖ft ρ (ξ₀ - η)‖ₑ) := hw.mul (hv.mul hm)
    rw [hft, ← lintegral_const_mul _ hwv]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun η ↦ ?_)
    rw [enorm_mul]
    have h3 : ‖Φ η‖ₑ ≤ ENNReal.ofReal C * (w η * v η) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC.le]
      refine ENNReal.ofReal_le_ofReal ((hdec η).trans (le_of_eq ?_))
      rw [← Real.rpow_add (by positivity)]
      congr 2
      push_cast; ring
    calc _ ≤ ENNReal.ofReal C * (w η * v η) * ‖ft ρ (ξ₀ - η)‖ₑ := by gcongr
      _ = _ := by ring
  have hshift : ∫⁻ η, v η * ‖ft ρ (ξ₀ - η)‖ₑ ^ 2 =
      ∫⁻ ξ, ‖ft ρ ξ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ξ - ξ₀‖) ^ (-(l : ℝ))) := by
    rw [← lintegral_sub_left_eq_self (fun ξ ↦ ‖ft ρ ξ‖ₑ ^ 2 *
      ENNReal.ofReal ((1 + ‖ξ - ξ₀‖) ^ (-(l : ℝ)))) ξ₀]
    refine lintegral_congr fun η ↦ ?_
    rw [sub_sub_cancel_left, norm_neg, mul_comm]
  calc ‖ft ρ ξ₀‖ₑ ^ 2 ≤ (ENNReal.ofReal C * ∫⁻ η, w η * (v η * ‖ft ρ (ξ₀ - η)‖ₑ)) ^ 2 := by gcongr
    _ = ENNReal.ofReal C ^ 2 * (∫⁻ η, w η * (v η * ‖ft ρ (ξ₀ - η)‖ₑ)) ^ 2 := mul_pow _ _ _
    _ ≤ ENNReal.ofReal C ^ 2 * ((∫⁻ η, w η ^ 2) * ∫⁻ η, (v η * ‖ft ρ (ξ₀ - η)‖ₑ) ^ 2) := by
        gcongr
        exact cs_lintegral _ hw.aemeasurable (hv.mul hm).aemeasurable
    _ ≤ ENNReal.ofReal C ^ 2 * (J * ∫⁻ η, v η * ‖ft ρ (ξ₀ - η)‖ₑ ^ 2) := by
        refine mul_le_mul_right (mul_le_mul' (lintegral_mono fun η ↦ hle1 n η)
          (lintegral_mono fun η ↦ ?_)) _
        rw [mul_pow]
        exact mul_le_mul_left (hle1 l η) _
    _ ≤ _ := by
        rw [hshift, ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hC.le]
        gcongr
        exact (ENNReal.ofReal_toReal hJfin).symm.le.trans
          (ENNReal.ofReal_le_ofReal (by linarith))

private theorem PAt_norm_le {b : ℝ} (hb : 0 < b) {A : M → κ → ℝ}
    (hA : A ∈ closedBall (0 : M → κ → ℝ) b) (ζ : M → ℝ) :
    ‖PAt A ζ‖ ≤ (1 + dm M * b) * ‖ζ‖ := by
  rw [mem_closedBall_zero_iff] at hA
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q ↦ ?_
  cases q with
  | inl i =>
    simp only [PAt, Sum.elim_inl, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    have h : ∀ a ∈ Finset.univ, ‖A a i * ζ a‖ ≤ b * ‖ζ‖ := fun a _ ↦ by
      rw [norm_mul]
      exact mul_le_mul (((norm_le_pi_norm (A a) i).trans (norm_le_pi_norm A a)).trans hA)
        (norm_le_pi_norm ζ a) (norm_nonneg _) hb.le
    calc _ ≤ Finset.univ.card • (b * ‖ζ‖) := Finset.sum_le_card_nsmul Finset.univ _ _ h
      _ = dm M * b * ‖ζ‖ := by rw [nsmul_eq_mul, Finset.card_univ]; simp only [dm]; ring
      _ ≤ _ := by gcongr; linarith
  | inr a =>
    simp only [PAt, Sum.elim_inr]
    calc ‖ζ a‖ ≤ 1 * ‖ζ‖ := by rw [one_mul]; exact norm_le_pi_norm ζ a
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)

/-- The three factors that bound a high power of the distance to the plane. -/
private theorem split_power {b : ℝ} (hb : 0 < b) {a : ℝ} (ha : 0 ≤ a) {p : ℕ} (hp : a ≤ p)
    {A : M → κ → ℝ} (hA : A ∈ closedBall (0 : M → κ → ℝ) b) (ζ : M → ℝ) (ξ : κ ⊕ M → ℝ) :
    (1 + ‖ξ - PAt A ζ‖) ^ (-((3 * p : ℕ) : ℝ)) ≤
      (1 + ‖fun i ↦ ξ (Sum.inl i) + ∑ c, A c i * ζ c‖) ^ (-(p : ℝ)) *
      (1 + ‖(fun c ↦ ξ (Sum.inr c)) - ζ‖) ^ (-(p : ℝ)) *
      ((1 + dm M * b) ^ a * (1 + ‖ζ‖) ^ a * (1 + ‖ξ‖) ^ (-a)) := by
  set D : ℝ := 1 + ‖ξ - PAt A ζ‖ with hD
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (norm_nonneg _)
  have hD0 : 0 < D := by linarith
  have h1 : ‖fun i ↦ ξ (Sum.inl i) + ∑ c, A c i * ζ c‖ ≤ ‖ξ - PAt A ζ‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by
      have := norm_le_pi_norm (ξ - PAt A ζ) (Sum.inl i)
      simpa only [PAt, Pi.sub_apply, Sum.elim_inl, sub_neg_eq_add] using this
  have h2 : ‖(fun c ↦ ξ (Sum.inr c)) - ζ‖ ≤ ‖ξ - PAt A ζ‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c ↦ by
      have := norm_le_pi_norm (ξ - PAt A ζ) (Sum.inr c)
      simpa only [PAt, Pi.sub_apply, Sum.elim_inr] using this
  have h3 : 1 + ‖ξ‖ ≤ (1 + dm M * b) * (1 + ‖ζ‖) * D := by
    have h4 : ‖ξ‖ ≤ ‖PAt A ζ‖ + ‖ξ - PAt A ζ‖ := by
      have := norm_add_le (PAt A ζ) (ξ - PAt A ζ)
      rwa [add_sub_cancel] at this
    have h5 := PAt_norm_le hb hA ζ
    have h6 : 1 ≤ (1 + dm M * b) := le_add_of_nonneg_right (by positivity)
    have h7 : 1 + ‖ξ‖ ≤ (1 + dm M * b) * ‖ζ‖ + D := by rw [hD]; linarith
    have h8 : 0 ≤ (1 + dm M * b) * ‖ζ‖ := by positivity
    calc 1 + ‖ξ‖ ≤ (1 + dm M * b) * ‖ζ‖ * D + (1 + dm M * b) * D := by nlinarith
      _ = _ := by ring
  have e0 : D ^ (-((3 * p : ℕ) : ℝ)) = D ^ (-(p : ℝ)) * D ^ (-(p : ℝ)) * D ^ (-(p : ℝ)) := by
    rw [← Real.rpow_add hD0, ← Real.rpow_add hD0]
    congr 1; push_cast; ring
  have hpn : -(p : ℝ) ≤ 0 := by simp
  have e1 : D ^ (-(p : ℝ)) ≤ (1 + ‖fun i ↦ ξ (Sum.inl i) + ∑ c, A c i * ζ c‖) ^ (-(p : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [hD]; linarith) hpn
  have e2 : D ^ (-(p : ℝ)) ≤ (1 + ‖(fun c ↦ ξ (Sum.inr c)) - ζ‖) ^ (-(p : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [hD]; linarith) hpn
  have e3 : D ^ (-(p : ℝ)) ≤ (1 + dm M * b) ^ a * (1 + ‖ζ‖) ^ a * (1 + ‖ξ‖) ^ (-a) := by
    calc D ^ (-(p : ℝ)) ≤ D ^ (-a) := Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
      _ ≤ _ := by
        rw [Real.rpow_neg hD0.le, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖),
          ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow hD0.le (by positivity)]
        exact Real.rpow_le_rpow (by positivity) (h3.trans (le_of_eq (by ring))) ha
  rw [e0]
  exact mul_le_mul (mul_le_mul e1 e2 (by positivity) (by positivity)) e3 (by positivity)
    (by positivity)

theorem restrict_gen (b C θ R Q : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ : θ < dm κ)
    (hQ : 0 ≤ Q) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ ω : Measure (M → κ → ℝ), IsFiniteMeasure ω → ω (closedBall 0 b)ᶜ = 0 →
      Growth ω (dm M * dm κ - θ) C →
      ∀ ρ : Measure (κ ⊕ M → ℝ), IsFiniteMeasure ρ → ρ (closedBall 0 R)ᶜ = 0 →
      ∀ (φ : (M → ℝ) → ℝ≥0∞) (ψ : (κ ⊕ M → ℝ) → ℝ≥0∞), Measurable φ → Measurable ψ →
        (∀ A ∈ closedBall (0 : M → κ → ℝ) b, ∀ ζ ξ,
          φ ζ ≤ ψ ξ * ENNReal.ofReal ((1 + ‖ξ - PAt A ζ‖) ^ Q)) →
        ∫⁻ A, (∫⁻ ζ, φ ζ * ‖ft ρ (PAt A ζ)‖ₑ ^ 2) ∂ω ≤ ENNReal.ofReal C' *
          ∫⁻ ξ, ψ ξ * ENNReal.ofReal ((1 + ‖ξ‖) ^ (-(dm κ - θ))) * ‖ft ρ ξ‖ₑ ^ 2 := by
  set a : ℝ := dm κ - θ with ha
  have ha0 : 0 < a := by linarith
  obtain ⟨p₀, hp₀⟩ := exists_nat_gt a
  set p : ℕ := max p₀ (Fintype.card M + 1) with hp
  have hpa : a < p := hp₀.trans_le (by exact_mod_cast le_max_left _ _)
  have hpM : Fintype.card M < p := Nat.lt_of_succ_le (le_max_right _ _)
  set l : ℕ := 3 * p + ⌈Q⌉₊ with hl
  obtain ⟨C₁, hC₁, h1⟩ := ft_sq_le_smooth (ι := κ ⊕ M) R l
  obtain ⟨C₂, hC₂, h2⟩ := weight_high (M := M) (I := κ) b C θ p hb hC hθ0 hθ hpa
  set J : ℝ≥0∞ := ∫⁻ η : M → ℝ, ENNReal.ofReal ((1 + ‖η‖) ^ (-(p : ℝ))) with hJ
  have hJfin : J ≠ ∞ := weight_finite p hpM
  set c : ℝ := (1 + dm M * b) ^ a with hc
  have hc0 : 0 < c := by positivity
  refine ⟨C₁ * (c * (C₂ * (J.toReal + 1))), by positivity,
    fun ω hfin hω hg ρ hρfin hρ φ ψ hφ hψ hw ↦ ?_⟩
  let H : (κ ⊕ M → ℝ) → ℝ≥0∞ := fun ξ ↦
    ψ ξ * ENNReal.ofReal ((1 + ‖ξ‖) ^ (-a)) * ‖ft ρ ξ‖ₑ ^ 2
  have hH : Measurable H := by
    have h3 : Measurable fun ξ : κ ⊕ M → ℝ ↦ (1 + ‖ξ‖) ^ (-a) := by fun_prop
    exact (hψ.mul h3.ennreal_ofReal).mul ((continuous_ft ρ).measurable.enorm.pow_const 2)
  let w : (κ → ℝ) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((1 + ‖y‖) ^ (-(p : ℝ)))
  have hwm : Measurable w := by
    have : Measurable fun y : κ → ℝ ↦ (1 + ‖y‖) ^ (-(p : ℝ)) := by fun_prop
    exact this.ennreal_ofReal
  let v : (M → ℝ) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((1 + ‖y‖) ^ (-(p : ℝ)))
  have hvm : Measurable v := by
    have : Measurable fun y : M → ℝ ↦ (1 + ‖y‖) ^ (-(p : ℝ)) := by fun_prop
    exact this.ennreal_ofReal
  let z : (M → ℝ) → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal ((1 + ‖ζ‖) ^ a)
  have hzm : Measurable z := by
    have : Measurable fun y : M → ℝ ↦ (1 + ‖y‖) ^ a := by fun_prop
    exact this.ennreal_ofReal
  let y₁ : (M → κ → ℝ) → (M → ℝ) → (κ ⊕ M → ℝ) → κ → ℝ :=
    fun A ζ ξ i ↦ ξ (Sum.inl i) + ∑ c, A c i * ζ c
  have hy₁ : Continuous fun q : (M → κ → ℝ) × (M → ℝ) × (κ ⊕ M → ℝ) ↦ y₁ q.1 q.2.1 q.2.2 := by
    simp only [y₁]; fun_prop
  have hy₂ : Continuous fun q : (M → ℝ) × (κ ⊕ M → ℝ) ↦ (fun c ↦ q.2 (Sum.inr c)) - q.1 := by
    fun_prop
  let F : (M → κ → ℝ) → (M → ℝ) → (κ ⊕ M → ℝ) → ℝ≥0∞ := fun A ζ ξ ↦
    H ξ * (v ((fun c ↦ ξ (Sum.inr c)) - ζ) * (z ζ * w (y₁ A ζ ξ)))
  have hF : Measurable fun q : (M → κ → ℝ) × (M → ℝ) × (κ ⊕ M → ℝ) ↦ F q.1 q.2.1 q.2.2 :=
    (hH.comp (measurable_snd.comp measurable_snd)).mul
      ((hvm.comp (hy₂.measurable.comp measurable_snd)).mul
        ((hzm.comp (measurable_fst.comp measurable_snd)).mul (hwm.comp hy₁.measurable)))
  have hbox : ∀ᵐ A ∂ω, A ∈ closedBall (0 : M → κ → ℝ) b := by
    rw [ae_iff]; exact hω
  -- the pointwise bound
  have hpt : ∀ A ∈ closedBall (0 : M → κ → ℝ) b, ∀ ζ,
      φ ζ * ‖ft ρ (PAt A ζ)‖ₑ ^ 2 ≤ ENNReal.ofReal (C₁ * c) * ∫⁻ ξ, F A ζ ξ := by
    intro A hA ζ
    have hFm : Measurable fun ξ ↦ F A ζ ξ :=
      hF.comp (by fun_prop : Measurable fun ξ : κ ⊕ M → ℝ ↦ (A, ζ, ξ))
    have hm1 : Measurable fun ξ : κ ⊕ M → ℝ ↦ ‖ft ρ ξ‖ₑ ^ 2 *
        ENNReal.ofReal ((1 + ‖ξ - PAt A ζ‖) ^ (-(l : ℝ))) := by
      have : Measurable fun ξ : κ ⊕ M → ℝ ↦ (1 + ‖ξ - PAt A ζ‖) ^ (-(l : ℝ)) := by fun_prop
      exact ((continuous_ft ρ).measurable.enorm.pow_const 2).mul this.ennreal_ofReal
    rw [ENNReal.ofReal_mul hC₁.le, mul_assoc, ← lintegral_const_mul _ hFm]
    calc φ ζ * ‖ft ρ (PAt A ζ)‖ₑ ^ 2 ≤ φ ζ * (ENNReal.ofReal C₁ *
          ∫⁻ ξ, ‖ft ρ ξ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ξ - PAt A ζ‖) ^ (-(l : ℝ)))) := by
          gcongr; exact h1 ρ hρfin hρ _
      _ = ENNReal.ofReal C₁ * ∫⁻ ξ, φ ζ *
          (‖ft ρ ξ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ξ - PAt A ζ‖) ^ (-(l : ℝ)))) := by
          rw [lintegral_const_mul _ hm1]; ring
      _ ≤ _ := by
          refine mul_le_mul_right (lintegral_mono fun ξ ↦ ?_) _
          have hD1 : (1 : ℝ) ≤ 1 + ‖ξ - PAt A ζ‖ := le_add_of_nonneg_right (norm_nonneg _)
          have hD0 : (0 : ℝ) < 1 + ‖ξ - PAt A ζ‖ := by linarith
          have h4 : (1 + ‖ξ - PAt A ζ‖) ^ Q * (1 + ‖ξ - PAt A ζ‖) ^ (-(l : ℝ)) ≤
              (1 + ‖ξ - PAt A ζ‖) ^ (-((3 * p : ℕ) : ℝ)) := by
            rw [← Real.rpow_add hD0]
            refine Real.rpow_le_rpow_of_exponent_le hD1 ?_
            have := Nat.le_ceil Q
            rw [hl]; push_cast; linarith
          have h5 := h4.trans (split_power hb ha0.le hpa.le hA ζ ξ)
          calc φ ζ * (‖ft ρ ξ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ξ - PAt A ζ‖) ^ (-(l : ℝ))))
              ≤ ψ ξ * ENNReal.ofReal ((1 + ‖ξ - PAt A ζ‖) ^ Q) *
                (‖ft ρ ξ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ξ - PAt A ζ‖) ^ (-(l : ℝ)))) := by
                gcongr; exact hw A hA ζ ξ
            _ = ψ ξ * ‖ft ρ ξ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ξ - PAt A ζ‖) ^ Q *
                (1 + ‖ξ - PAt A ζ‖) ^ (-(l : ℝ))) := by
                rw [ENNReal.ofReal_mul (by positivity)]; ring
            _ ≤ ψ ξ * ‖ft ρ ξ‖ₑ ^ 2 * ENNReal.ofReal
                ((1 + ‖fun i ↦ ξ (Sum.inl i) + ∑ c, A c i * ζ c‖) ^ (-(p : ℝ)) *
                  (1 + ‖(fun c ↦ ξ (Sum.inr c)) - ζ‖) ^ (-(p : ℝ)) *
                  (c * (1 + ‖ζ‖) ^ a * (1 + ‖ξ‖) ^ (-a))) :=
                mul_le_mul_right (ENNReal.ofReal_le_ofReal h5) _
            _ = _ := by
                rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
                  ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
                simp only [F, H, v, z, w, y₁]
                ring
  -- the integral over the matrices and the frequencies of the target
  have hinner : ∀ ξ, ∫⁻ ζ, ∫⁻ A, F A ζ ξ ∂ω ≤ H ξ * (ENNReal.ofReal C₂ * J) := by
    intro ξ
    have h3 : ∀ ζ, ∫⁻ A, F A ζ ξ ∂ω ≤
        H ξ * (ENNReal.ofReal C₂ * v ((fun c ↦ ξ (Sum.inr c)) - ζ)) := by
      intro ζ
      have hm : Measurable fun A ↦ w (y₁ A ζ ξ) :=
        hwm.comp (hy₁.measurable.comp (by fun_prop :
          Measurable fun A : M → κ → ℝ ↦ (A, ζ, ξ)))
      simp only [F]
      rw [lintegral_const_mul _ ((hm.const_mul _).const_mul _), lintegral_const_mul _
        (hm.const_mul _), lintegral_const_mul _ hm]
      have h4 : z ζ * ∫⁻ A, w (y₁ A ζ ξ) ∂ω ≤ ENNReal.ofReal C₂ := by
        refine (mul_le_mul_right (h2 ω hω hg ζ fun i ↦ ξ (Sum.inl i)) _).trans (le_of_eq ?_)
        simp only [z]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_left_comm, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero,
          mul_one]
      calc _ ≤ H ξ * (v ((fun c ↦ ξ (Sum.inr c)) - ζ) * ENNReal.ofReal C₂) := by gcongr
        _ = _ := by ring
    have hm2 : Measurable fun ζ : M → ℝ ↦ v ((fun c ↦ ξ (Sum.inr c)) - ζ) :=
      hvm.comp (measurable_const.sub measurable_id)
    refine (lintegral_mono h3).trans (le_of_eq ?_)
    rw [lintegral_const_mul _ (hm2.const_mul _), lintegral_const_mul _ hm2,
      lintegral_sub_left_eq_self v (fun c ↦ ξ (Sum.inr c))]
  have hFm2 : ∀ A, Measurable fun ζ ↦ ∫⁻ ξ, F A ζ ξ := fun A ↦
    Measurable.lintegral_prod_right' (f := fun q : (M → ℝ) × (κ ⊕ M → ℝ) ↦ F A q.1 q.2)
      (hF.comp (by fun_prop : Measurable fun q : (M → ℝ) × (κ ⊕ M → ℝ) ↦ (A, q.1, q.2)))
  have hFm3 : Measurable fun A ↦ ∫⁻ ζ, ∫⁻ ξ, F A ζ ξ := by
    have h3 : Measurable fun q : (M → κ → ℝ) × (M → ℝ) ↦ ∫⁻ ξ, F q.1 q.2 ξ :=
      Measurable.lintegral_prod_right'
        (f := fun q : ((M → κ → ℝ) × (M → ℝ)) × (κ ⊕ M → ℝ) ↦ F q.1.1 q.1.2 q.2)
        (hF.comp (by fun_prop : Measurable fun q : ((M → κ → ℝ) × (M → ℝ)) × (κ ⊕ M → ℝ) ↦
          (q.1.1, q.1.2, q.2)))
    exact h3.lintegral_prod_right'
  calc _ ≤ ∫⁻ A, (ENNReal.ofReal (C₁ * c) * ∫⁻ ζ, (∫⁻ ξ, F A ζ ξ)) ∂ω := by
        refine lintegral_mono_ae (hbox.mono fun A hA ↦ ?_)
        rw [← lintegral_const_mul _ (hFm2 A)]
        exact lintegral_mono (hpt A hA)
    _ = ENNReal.ofReal (C₁ * c) * ∫⁻ ξ, ∫⁻ ζ, ∫⁻ A, F A ζ ξ ∂ω := by
        rw [lintegral_const_mul _ hFm3, lintegral_swap3 ω volume volume F hF]
    _ ≤ ENNReal.ofReal (C₁ * c) * ∫⁻ ξ, H ξ * (ENNReal.ofReal C₂ * J) := by
        gcongr with ξ; exact hinner ξ
    _ = ENNReal.ofReal (C₁ * c) * (ENNReal.ofReal C₂ * J) * ∫⁻ ξ, H ξ := by
        rw [lintegral_mul_const _ hH]; ring
    _ ≤ _ := by
        gcongr
        rw [← mul_assoc C₁, ENNReal.ofReal_mul (p := C₁ * c) (by positivity),
          ENNReal.ofReal_mul (p := C₂) hC₂.le]
        gcongr
        exact (ENNReal.ofReal_toReal hJfin).symm.le.trans
          (ENNReal.ofReal_le_ofReal (by linarith))

end NullSec
