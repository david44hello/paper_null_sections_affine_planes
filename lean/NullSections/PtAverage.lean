-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.PtMollify

/-!
# Averages along planes on the Fourier side

On average over the planes a function of high frequency has small averages.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

/-- The component of a frequency along the graph of `X`. -/
private def cmp (X : M → I → ℝ) (ξ : I ⊕ M → ℝ) : I → ℝ :=
  fun i ↦ ξ (Sum.inl i) + ∑ a, X a i * ξ (Sum.inr a)

private theorem continuous_cmp : Continuous fun p : (M → I → ℝ) × (I ⊕ M → ℝ) ↦ cmp p.1 p.2 := by
  unfold cmp; fun_prop

private theorem up_dot (X : M → I → ℝ) (w : I → ℝ) (ξ : I ⊕ M → ℝ) :
    ∑ j, up X w j * ξ j = ∑ i, w i * cmp X ξ i := by
  simp only [up, cmp, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_add,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

private theorem continuous_up' (X : M → I → ℝ) : Continuous (up X) := by
  refine continuous_pi fun i ↦ ?_
  cases i <;> simp only [up, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

/-- The average on the Fourier side. -/
private theorem avg_fourier {χ : (I → ℝ) → ℝ} (hχc : Continuous χ) (hχi : Integrable χ)
    {u f : (I ⊕ M → ℝ) → ℂ} (hu : Integrable u)
    (hf : ∀ y, f y = ∫ ξ, u ξ *
      Complex.exp (((2 * Real.pi * ∑ j, y j * ξ j : ℝ) : ℂ) * Complex.I))
    (Φ : (I → ℝ) → ℂ) (hΦ : ∀ η, Φ η = ∫ v, (χ v : ℂ) *
      Complex.exp (((-(2 * Real.pi * ∑ j, v j * η j) : ℝ) : ℂ) * Complex.I))
    (a : ℝ) (X : M → I → ℝ) (y : I ⊕ M → ℝ) :
    planeAvg χ a X f y = ∫ ξ, (u ξ * Φ (-(a • cmp X ξ))) *
      Complex.exp (((2 * Real.pi * ∑ j, y j * ξ j : ℝ) : ℂ) * Complex.I) := by
  let F : (I → ℝ) → (I ⊕ M → ℝ) → ℂ := fun v ξ ↦ (χ v : ℂ) * (u ξ *
    Complex.exp (((2 * Real.pi * ∑ j, (y + up X (a • v)) j * ξ j : ℝ) : ℂ) * Complex.I))
  have hexp : ∀ v ξ, Complex.exp (((2 * Real.pi * ∑ j, (y + up X (a • v)) j * ξ j : ℝ) : ℂ) *
      Complex.I) = Complex.exp (((2 * Real.pi * ∑ j, y j * ξ j : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((-(2 * Real.pi * ∑ j, v j * (-(a • cmp X ξ)) j) : ℝ) : ℂ) * Complex.I) := by
    intro v ξ
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    congr 3
    have h1 : ∑ j, (y + up X (a • v)) j * ξ j =
        ∑ j, y j * ξ j + ∑ i, (a • v) i * cmp X ξ i := by
      rw [← up_dot]
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have h2 : ∑ j, v j * (-(a • cmp X ξ)) j = -∑ i, (a • v) i * cmp X ξ i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, h2]
    ring
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    have h1 : Integrable (fun p : (I → ℝ) × (I ⊕ M → ℝ) ↦ (χ p.1 : ℂ) * u p.2)
        (volume.prod volume) := hχi.ofReal.mul_prod hu
    have h2 : Continuous fun p : (I → ℝ) × (I ⊕ M → ℝ) ↦ Complex.exp
        (((2 * Real.pi * ∑ j, (y + up X (a • p.1)) j * p.2 j : ℝ) : ℂ) * Complex.I) := by
      have h3 : Continuous fun p : (I → ℝ) × (I ⊕ M → ℝ) ↦ y + up X (a • p.1) :=
        continuous_const.add ((continuous_up' X).comp (continuous_fst.const_smul a))
      have h4 : Continuous fun p : (I → ℝ) × (I ⊕ M → ℝ) ↦
          ∑ j, (y + up X (a • p.1)) j * p.2 j :=
        continuous_finsetSum _ fun j _ ↦
          ((continuous_apply j).comp h3).mul ((continuous_apply j).comp continuous_snd)
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul h4)).mul continuous_const)
    refine (h1.mul_bdd (c := 1) h2.aestronglyMeasurable
      (ae_of_all _ fun p ↦ (Complex.norm_exp_ofReal_mul_I _).le)).congr (ae_of_all _ fun p ↦ ?_)
    simp only [Function.uncurry, F]
    ring
  have e1 : ∀ v, (χ v : ℂ) * f (y + up X (a • v)) = ∫ ξ, F v ξ := fun v ↦ by
    rw [hf, ← integral_const_mul]
  unfold planeAvg
  simp only [e1]
  rw [integral_integral_swap hF]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only
  rw [hΦ, mul_assoc, ← integral_mul_const, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  simp only [F, hexp]
  ring

/-- For most planes the component of a frequency along the plane is large. -/
private theorem comp_weight (b : ℝ) (hb : 0 < b) : ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (ξ : I ⊕ M → ℝ),
    0 < a → ξ ≠ 0 → ∫⁻ X in closedBall (0 : M → I → ℝ) b,
      ENNReal.ofReal ((1 + ‖a • cmp X ξ‖) ^ (-((Fintype.card I + 1 : ℕ) : ℝ))) ≤
        ENNReal.ofReal (C * (a * ‖ξ‖) ^ (-dm I)) := by
  set n : ℕ := Fintype.card I + 1 with hn
  obtain ⟨C₀, hC₀, h0⟩ := lintegral_dot_le (ι := M) (L := I) b hb
  set c : ℝ := 2 * dm M * b + 1 with hc
  have hc0 : 0 < c := by positivity
  have hc1 : 1 ≤ c := by rw [hc]; linarith [show 0 ≤ 2 * dm M * b by positivity]
  have hJ : Integrable fun w : I → ℝ ↦ (1 + ‖w‖) ^ (-(n : ℝ)) :=
    integrable_one_add_norm (by
      rw [Module.finrank_fintype_fun_eq_card]; exact_mod_cast Nat.lt_succ_self _)
  set J : ℝ := ∫ w : I → ℝ, (1 + ‖w‖) ^ (-(n : ℝ)) with hJd
  have hJ0 : 0 ≤ J := integral_nonneg fun w ↦ by positivity
  have hJl : ∫⁻ w : I → ℝ, ENNReal.ofReal ((1 + ‖w‖) ^ (-(n : ℝ))) = ENNReal.ofReal J :=
    (ofReal_integral_eq_lintegral_ofReal hJ (ae_of_all _ fun w ↦ by positivity)).symm
  set V : ℝ := (volume (closedBall (0 : M → I → ℝ) b)).toReal with hV
  have hVe : volume (closedBall (0 : M → I → ℝ) b) = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal (isCompact_closedBall _ _).measure_lt_top.ne).symm
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨V * 2 ^ dm I + C₀ * c ^ dm I * J + 1, by positivity, fun a ξ ha hξ ↦ ?_⟩
  have hx : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hax : 0 < a * ‖ξ‖ := by positivity
  set ζ : M → ℝ := fun m ↦ ξ (Sum.inr m) with hζ
  have hζx : ‖ζ‖ ≤ ‖ξ‖ := (pi_norm_le_iff_of_nonneg hx.le).2 fun m ↦ norm_le_pi_norm ξ _
  rcases lt_or_ge (c * ‖ζ‖) ‖ξ‖ with h | h
  · -- the first part of the frequency dominates
    have hlow : ∀ X ∈ closedBall (0 : M → I → ℝ) b, ‖ξ‖ / 2 ≤ ‖cmp X ξ‖ := by
      intro X hX
      rw [mem_closedBall_zero_iff] at hX
      have h1 : ∃ i, ‖ξ‖ = ‖ξ (Sum.inl i)‖ := by
        have hne : Nonempty (I ⊕ M) := by
          by_contra hh
          rw [not_nonempty_iff] at hh
          exact hξ (Subsingleton.elim _ _)
        obtain ⟨q, hq⟩ := Finite.exists_max fun q ↦ ‖ξ q‖
        have hq' : ‖ξ‖ = ‖ξ q‖ :=
          le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hq) (norm_le_pi_norm ξ q)
        cases q with
        | inl i => exact ⟨i, hq'⟩
        | inr m =>
          exfalso
          have h2 : ‖ξ‖ ≤ ‖ζ‖ := hq'.le.trans (norm_le_pi_norm ζ m)
          nlinarith [norm_nonneg ζ]
      obtain ⟨i, hi⟩ := h1
      have h3 : ‖∑ m, X m i * ξ (Sum.inr m)‖ ≤ dm M * (b * ‖ζ‖) := by
        refine (norm_sum_le _ _).trans ?_
        have h4 : ∀ m ∈ Finset.univ, ‖X m i * ξ (Sum.inr m)‖ ≤ b * ‖ζ‖ := fun m _ ↦ by
          rw [norm_mul]
          exact mul_le_mul (((norm_le_pi_norm (X m) i).trans (norm_le_pi_norm X m)).trans hX)
            (norm_le_pi_norm ζ m) (norm_nonneg _) hb.le
        simpa [dm] using Finset.sum_le_card_nsmul Finset.univ _ _ h4
      have h5 : ‖ξ (Sum.inl i)‖ - ‖∑ m, X m i * ξ (Sum.inr m)‖ ≤ ‖cmp X ξ i‖ := by
        have := norm_sub_norm_le (ξ (Sum.inl i)) (-∑ m, X m i * ξ (Sum.inr m))
        rwa [norm_neg, sub_neg_eq_add] at this
      have h6 := norm_le_pi_norm (cmp X ξ) i
      have h7 : 2 * (dm M * (b * ‖ζ‖)) ≤ c * ‖ζ‖ := by rw [hc]; nlinarith [norm_nonneg ζ]
      rw [← hi] at h5
      linarith
    calc _ ≤ ∫⁻ _ in closedBall (0 : M → I → ℝ) b, ENNReal.ofReal (2 ^ dm I * (a * ‖ξ‖) ^ (-dm I)) := by
          refine setLIntegral_mono' measurableSet_closedBall fun X hX ↦ ENNReal.ofReal_le_ofReal ?_
          have h1 : a * ‖ξ‖ / 2 ≤ 1 + ‖a • cmp X ξ‖ := by
            rw [norm_smul, Real.norm_of_nonneg ha.le]
            have := mul_le_mul_of_nonneg_left (hlow X hX) ha.le
            linarith
          have h2 : 1 ≤ 1 + ‖a • cmp X ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
          calc (1 + ‖a • cmp X ξ‖) ^ (-(n : ℝ)) ≤ (1 + ‖a • cmp X ξ‖) ^ (-dm I) :=
                Real.rpow_le_rpow_of_exponent_le h2 (by rw [hn]; push_cast; linarith)
            _ ≤ (a * ‖ξ‖ / 2) ^ (-dm I) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by simp)
            _ = _ := by
                rw [Real.div_rpow hax.le two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul,
                  mul_comm]
      _ = ENNReal.ofReal (2 ^ dm I * (a * ‖ξ‖) ^ (-dm I) * V) := by
          rw [setLIntegral_const, hVe, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc 2 ^ dm I * (a * ‖ξ‖) ^ (-dm I) * V = V * 2 ^ dm I * (a * ‖ξ‖) ^ (-dm I) := by ring
            _ ≤ _ := by gcongr; linarith [show 0 ≤ C₀ * c ^ dm I * J by positivity]
  · -- the second part of the frequency is large
    have hz : 0 < ‖ζ‖ := by
      by_contra hh
      have : ‖ζ‖ = 0 := le_antisymm (not_lt.1 hh) (norm_nonneg _)
      rw [this, mul_zero] at h; linarith
    have hζ0 : ζ ≠ 0 := norm_pos_iff.1 hz
    let g : (I → ℝ) → ℝ≥0∞ := fun w ↦ ENNReal.ofReal ((1 + ‖w‖) ^ (-(n : ℝ)))
    have hg : Measurable g := by
      have : Measurable fun w : I → ℝ ↦ (1 + ‖w‖) ^ (-(n : ℝ)) := by fun_prop
      exact this.ennreal_ofReal
    set ξ₁ : I → ℝ := fun i ↦ ξ (Sum.inl i) with hξ₁
    have hcm : ∀ X, a • cmp X ξ = a • ξ₁ + a • (fun i ↦ ∑ m, X m i * ζ m) := fun X ↦ by
      rw [← smul_add]; rfl
    have h1 := h0 ζ hζ0 (fun w ↦ g (a • ξ₁ + a • w))
      (hg.comp (by fun_prop : Measurable fun w : I → ℝ ↦ a • ξ₁ + a • w))
    simp only [← hcm] at h1
    refine h1.trans ?_
    calc _ ≤ ENNReal.ofReal (C₀ * ‖ζ‖ ^ (-dm I)) * ∫⁻ w, g (a • ξ₁ + a • w) := by
          exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
      _ = ENNReal.ofReal (C₀ * ‖ζ‖ ^ (-dm I) * ((a ^ Fintype.card I)⁻¹ * J)) := by
          rw [lintegral_affine (a • ξ₁) ha g, hJl, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : ‖ζ‖ ^ (-dm I) ≤ c ^ dm I * ‖ξ‖ ^ (-dm I) := by
            have h3 : ‖ξ‖ / c ≤ ‖ζ‖ := (div_le_iff₀ hc0).2 (by linarith)
            calc ‖ζ‖ ^ (-dm I) ≤ (‖ξ‖ / c) ^ (-dm I) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by simp)
              _ = _ := by
                  rw [Real.div_rpow hx.le hc0.le, Real.rpow_neg hc0.le, div_inv_eq_mul, mul_comm]
          have h4 : (a ^ Fintype.card I)⁻¹ = a ^ (-dm I) := by
            rw [Real.rpow_neg ha.le, Real.rpow_natCast]
          rw [h4, Real.mul_rpow ha.le hx.le]
          calc C₀ * ‖ζ‖ ^ (-dm I) * (a ^ (-dm I) * J)
              ≤ C₀ * (c ^ dm I * ‖ξ‖ ^ (-dm I)) * (a ^ (-dm I) * J) := by gcongr
            _ = C₀ * c ^ dm I * J * (a ^ (-dm I) * ‖ξ‖ ^ (-dm I)) := by ring
            _ ≤ _ := by gcongr; linarith [show 0 ≤ V * 2 ^ dm I by positivity]

theorem planeAvg_sq_le (b c : ℝ) (hb : 0 < b) (hc : 0 < c) {χ : (I → ℝ) → ℝ} (hχ : IsBump χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : ℕ) (u f : (I ⊕ M → ℝ) → ℂ), MemLp u 2 volume → Integrable u →
      (∀ y, f y = ∫ ξ, u ξ * Complex.exp (((2 * Real.pi * ∑ j, y j * ξ j : ℝ) : ℂ) * Complex.I)) →
      (∀ ξ, ‖ξ‖ < c * 2 ^ i → u ξ = 0) → ∀ l : ℕ,
      ∫⁻ X in closedBall (0 : M → I → ℝ) b, ∫⁻ y, ‖planeAvg χ ((2 : ℝ)⁻¹ ^ l) X f y‖ₑ ^ 2 ≤
        ENNReal.ofReal (C * min 1 ((2 : ℝ) ^ (((l : ℝ) - i) * dm I))) * ∫⁻ ξ, ‖u ξ‖ₑ ^ 2 := by
  have hχc : Continuous χ := hχ.1.continuous
  have hcs : HasCompactSupport χ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : I → ℝ) 1) fun v hv ↦ hχ.2.2.1 v hv
  have hχi : Integrable χ := hχc.integrable_of_hasCompactSupport hcs
  obtain ⟨Φ, hΦc, hΦd, hΦ1, -⟩ := bump_fourier (fun v ↦ (χ v : ℂ))
    (Complex.ofRealCLM.contDiff.comp hχ.1) (hcs.comp_left (g := Complex.ofReal) rfl)
  set n : ℕ := Fintype.card I + 1 with hn
  obtain ⟨C₁, hC₁, hdec⟩ := hΦd n
  obtain ⟨C₂, hC₂, h2⟩ := comp_weight (I := I) (M := M) b hb
  set V : ℝ := (volume (closedBall (0 : M → I → ℝ) b)).toReal with hV
  have hVe : volume (closedBall (0 : M → I → ℝ) b) = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal (isCompact_closedBall _ _).measure_lt_top.ne).symm
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨C₁ ^ 2 * (V + C₂ * c ^ (-dm I)), by positivity, fun i u f hu2 hu1 hf hlow l ↦ ?_⟩
  set a : ℝ := (2 : ℝ)⁻¹ ^ l with ha
  have ha0 : 0 < a := by positivity
  have hle1 : ∀ η : I → ℝ, (1 + ‖η‖) ^ (-(n : ℝ)) ≤ 1 := fun η ↦
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (norm_nonneg _)) (by simp)
  -- the square of the multiplier
  have hmul : ∀ (X : M → I → ℝ) (ξ : I ⊕ M → ℝ),
      ‖Φ (-(a • cmp X ξ))‖ₑ ^ 2 ≤ ENNReal.ofReal (C₁ ^ 2) *
      ENNReal.ofReal ((1 + ‖a • cmp X ξ‖) ^ (-(n : ℝ))) := by
    intro X ξ
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := hdec (-(a • cmp X ξ))
    rw [norm_neg] at h3
    set w : ℝ := (1 + ‖a • cmp X ξ‖) ^ (-(n : ℝ)) with hw
    have hw0 : 0 ≤ w := by positivity
    have hw1 : w ≤ 1 := hle1 _
    calc ‖Φ (-(a • cmp X ξ))‖ ^ 2 ≤ (C₁ * w) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ = C₁ ^ 2 * (w * w) := by ring
      _ ≤ C₁ ^ 2 * (w * 1) := by gcongr
      _ = _ := by rw [mul_one]
  have hplan : ∀ X : M → I → ℝ,
      ∫⁻ y, ‖planeAvg χ a X f y‖ₑ ^ 2 = ∫⁻ ξ, ‖u ξ * Φ (-(a • cmp X ξ))‖ₑ ^ 2 := by
    intro X
    have hc : Continuous fun ξ ↦ Φ (-(a • cmp X ξ)) :=
      hΦc.comp (((continuous_cmp.comp (Continuous.prodMk_right X)).const_smul a).neg)
    have hbd : ∀ ξ, ‖Φ (-(a • cmp X ξ))‖ ≤ C₁ := fun ξ ↦
      (hdec _).trans (mul_le_of_le_one_right hC₁.le (hle1 _))
    have hi : Integrable fun ξ ↦ u ξ * Φ (-(a • cmp X ξ)) :=
      hu1.mul_bdd hc.aestronglyMeasurable (ae_of_all _ hbd)
    have h3 : MemLp (fun ξ ↦ u ξ * Φ (-(a • cmp X ξ))) 2 volume := by
      refine (hu2.const_mul (C₁ : ℂ)).mono hi.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC₁.le, mul_comm]
      gcongr
      exact hbd ξ
    rw [← plancherel_fi _ hi h3]
    exact lintegral_congr fun y ↦ by rw [avg_fourier hχc hχi hu1 hf Φ hΦ1 a X y]
  simp only [hplan]
  have hum : AEMeasurable fun ξ ↦ ‖u ξ‖ₑ ^ 2 := hu1.aestronglyMeasurable.enorm.pow_const 2
  have hW : Measurable fun p : (M → I → ℝ) × (I ⊕ M → ℝ) ↦
      ENNReal.ofReal ((1 + ‖a • cmp p.1 p.2‖) ^ (-(n : ℝ))) := by
    have h3 : Measurable fun p : (M → I → ℝ) × (I ⊕ M → ℝ) ↦ ‖a • cmp p.1 p.2‖ :=
      (continuous_cmp.const_smul a).norm.measurable
    exact ((h3.const_add 1).pow_const _).ennreal_ofReal
  set m₀ : ℝ := min 1 ((2 : ℝ) ^ (((l : ℝ) - i) * dm I)) with hm₀
  -- the integral over the planes for one frequency
  have hin : ∀ ξ, ‖u ξ‖ₑ ^ 2 * ∫⁻ X in closedBall (0 : M → I → ℝ) b,
      ENNReal.ofReal ((1 + ‖a • cmp X ξ‖) ^ (-(n : ℝ))) ≤
        ‖u ξ‖ₑ ^ 2 * ENNReal.ofReal ((V + C₂ * c ^ (-dm I)) * m₀) := by
    intro ξ
    rcases lt_or_ge ‖ξ‖ (c * 2 ^ i) with hξ | hξ
    · rw [hlow ξ hξ]; simp
    · refine mul_le_mul_right ?_ _
      have hx : 0 < ‖ξ‖ := lt_of_lt_of_le (by positivity) hξ
      have h3 : ∫⁻ X in closedBall (0 : M → I → ℝ) b,
          ENNReal.ofReal ((1 + ‖a • cmp X ξ‖) ^ (-(n : ℝ))) ≤ ENNReal.ofReal V := by
        calc _ ≤ ∫⁻ _ in closedBall (0 : M → I → ℝ) b, 1 := lintegral_mono fun X ↦ by
              rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hle1 _)
          _ = _ := by rw [setLIntegral_one, hVe]
      have h4 := h2 a ξ ha0 (norm_pos_iff.1 hx)
      have h5 : (a * ‖ξ‖) ^ (-dm I) ≤ c ^ (-dm I) * 2 ^ (((l : ℝ) - i) * dm I) := by
        have h6 : a * (c * 2 ^ i) ≤ a * ‖ξ‖ := by gcongr
        calc (a * ‖ξ‖) ^ (-dm I) ≤ (a * (c * 2 ^ i)) ^ (-dm I) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) h6 (by simp)
          _ = (c * 2 ^ ((i : ℝ) - l)) ^ (-dm I) := by
              congr 1
              rw [ha, Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast, inv_pow]
              ring
          _ = _ := by
              rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul two_pos.le]
              congr 2; ring
      have hk : 0 < c ^ (-dm I) := by positivity
      rcases le_total (1 : ℝ) ((2 : ℝ) ^ (((l : ℝ) - i) * dm I)) with h7 | h7
      · rw [hm₀, min_eq_left h7, mul_one]
        exact h3.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity)))
      · rw [hm₀, min_eq_right h7]
        refine h4.trans (ENNReal.ofReal_le_ofReal ?_)
        calc C₂ * (a * ‖ξ‖) ^ (-dm I) ≤ C₂ * (c ^ (-dm I) * 2 ^ (((l : ℝ) - i) * dm I)) := by gcongr
          _ = C₂ * c ^ (-dm I) * 2 ^ (((l : ℝ) - i) * dm I) := by ring
          _ ≤ _ := by gcongr; linarith
  calc _ ≤ ∫⁻ X in closedBall (0 : M → I → ℝ) b, ∫⁻ ξ, ENNReal.ofReal (C₁ ^ 2) * (‖u ξ‖ₑ ^ 2 *
          ENNReal.ofReal ((1 + ‖a • cmp X ξ‖) ^ (-(n : ℝ)))) := by
        refine lintegral_mono fun X ↦ lintegral_mono fun ξ ↦ ?_
        simp only
        rw [enorm_mul, mul_pow]
        exact (mul_le_mul_right (hmul X ξ) _).trans (le_of_eq (by ring))
    _ = ENNReal.ofReal (C₁ ^ 2) * ∫⁻ X in closedBall (0 : M → I → ℝ) b, ∫⁻ ξ, ‖u ξ‖ₑ ^ 2 *
          ENNReal.ofReal ((1 + ‖a • cmp X ξ‖) ^ (-(n : ℝ))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun X ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (C₁ ^ 2) * ∫⁻ ξ, ∫⁻ X in closedBall (0 : M → I → ℝ) b, ‖u ξ‖ₑ ^ 2 *
          ENNReal.ofReal ((1 + ‖a • cmp X ξ‖) ^ (-(n : ℝ))) := by
        congr 1
        refine lintegral_lintegral_swap (f := fun X ξ ↦ ‖u ξ‖ₑ ^ 2 *
          ENNReal.ofReal ((1 + ‖a • cmp X ξ‖) ^ (-(n : ℝ)))) ?_
        exact (hum.comp_snd (μ := volume.restrict (closedBall (0 : M → I → ℝ) b))).mul hW.aemeasurable
    _ = ENNReal.ofReal (C₁ ^ 2) * ∫⁻ ξ, ‖u ξ‖ₑ ^ 2 * ∫⁻ X in closedBall (0 : M → I → ℝ) b,
          ENNReal.ofReal ((1 + ‖a • cmp X ξ‖) ^ (-(n : ℝ))) := by
        congr 1
        refine lintegral_congr fun ξ ↦ lintegral_const_mul' _ _ ?_
        exact ENNReal.pow_ne_top enorm_ne_top
    _ ≤ ENNReal.ofReal (C₁ ^ 2) * ∫⁻ ξ, ‖u ξ‖ₑ ^ 2 *
          ENNReal.ofReal ((V + C₂ * c ^ (-dm I)) * m₀) := mul_le_mul_right (lintegral_mono hin) _
    _ = _ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          mul_comm (∫⁻ ξ, ‖u ξ‖ₑ ^ 2), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc]

end NullSec
