-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Energy
public import NullSections.Strip
public import NullSections.Dual

/-!
# Densities on the intermediate spaces

Averages of the Fourier transform over the intermediate spaces, and a jointly measurable density.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

/-- The frequency of the large space with middle part `y`. -/
private def mid (ξ : I ⊕ M → ℝ) (y : L → ℝ) : (I ⊕ L) ⊕ M → ℝ :=
  Sum.elim (Sum.elim (fun i ↦ ξ (Sum.inl i)) y) fun a ↦ ξ (Sum.inr a)

private theorem continuous_mid :
    Continuous fun p : (I ⊕ M → ℝ) × (L → ℝ) ↦ (mid p.1 p.2 : (I ⊕ L) ⊕ M → ℝ) := by
  refine continuous_pi fun i ↦ ?_
  rcases i with (i | l) | a <;> simp only [mid, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

private theorem norm_le_mid (ξ : I ⊕ M → ℝ) (y : L → ℝ) :
    ‖ξ‖ ≤ ‖(mid ξ y : (I ⊕ L) ⊕ M → ℝ)‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
  cases i with
  | inl i => exact norm_le_pi_norm (mid ξ y : (I ⊕ L) ⊕ M → ℝ) (Sum.inl (Sum.inl i))
  | inr a => exact norm_le_pi_norm (mid ξ y : (I ⊕ L) ⊕ M → ℝ) (Sum.inr a)

private theorem mid_le (ξ : I ⊕ M → ℝ) (y : L → ℝ) :
    ‖(mid ξ y : (I ⊕ L) ⊕ M → ℝ)‖ ≤ max ‖ξ‖ ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2 fun i ↦ ?_
  rcases i with (i | l) | a
  · exact (norm_le_pi_norm ξ (Sum.inl i)).trans (le_max_left _ _)
  · exact (norm_le_pi_norm y l).trans (le_max_right _ _)
  · exact (norm_le_pi_norm ξ (Sum.inr a)).trans (le_max_left _ _)

/-- The integral over the large space, with the middle part inside. -/
private theorem lintegral_mid (F : ((I ⊕ L) ⊕ M → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ξ : I ⊕ M → ℝ, ∫⁻ y : L → ℝ, F (mid ξ y) = ∫⁻ η, F η := by
  have h1 : Measurable fun ξ : I ⊕ M → ℝ ↦ ∫⁻ y : L → ℝ, F (mid ξ y) :=
    (hF.comp continuous_mid.measurable).lintegral_prod_right'
  have h2 : Measurable fun z : I ⊕ L → ℝ ↦ ∫⁻ a : M → ℝ, F (Sum.elim z a) := by
    have h3 : Continuous fun p : (I ⊕ L → ℝ) × (M → ℝ) ↦
        (Sum.elim p.1 p.2 : (I ⊕ L) ⊕ M → ℝ) := by
      refine continuous_pi fun i ↦ ?_
      cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
    exact (hF.comp h3.measurable).lintegral_prod_right'
  rw [lintegral_sumType _ h1, lintegral_sumType F hF, lintegral_sumType _ h2]
  refine lintegral_congr fun i ↦ ?_
  have h4 : Measurable (Function.uncurry fun (a : M → ℝ) (y : L → ℝ) ↦
      F (Sum.elim (Sum.elim i y) a)) := by
    have h5 : Continuous fun p : (M → ℝ) × (L → ℝ) ↦
        (Sum.elim (Sum.elim i p.2) p.1 : (I ⊕ L) ⊕ M → ℝ) := by
      refine continuous_pi fun c ↦ ?_
      rcases c with (c | l) | a <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
    exact hF.comp h5.measurable
  exact lintegral_lintegral_swap h4.aemeasurable

private theorem weight_shift {C₀ β l : ℝ} (hC₀ : 0 < C₀) (hl : 0 ≤ l) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ (1 + C₀) * x →
      C₀ * x ^ (-l) * (1 + x) ^ β ≤ K * (1 + y) ^ (β - l) := by
  refine ⟨C₀ * 2 ^ l * (1 + C₀) ^ |β - l|, by positivity, fun x y hx hxy hy ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have h1 : x ^ (-l) ≤ 2 ^ l * (1 + x) ^ (-l) := by
    have h2 : (1 + x) / 2 ≤ x := by linarith
    calc x ^ (-l) ≤ ((1 + x) / 2) ^ (-l) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) h2 (by linarith)
      _ = _ := by
          rw [Real.div_rpow (by linarith) two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul,
            mul_comm]
  have h3 : (1 + x) ^ (β - l) ≤ (1 + C₀) ^ |β - l| * (1 + y) ^ (β - l) := by
    rcases le_total 0 (β - l) with h4 | h4
    · calc (1 + x) ^ (β - l) ≤ (1 + y) ^ (β - l) :=
            Real.rpow_le_rpow (by linarith) (by linarith) h4
        _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _)
            (Real.one_le_rpow (by linarith) (abs_nonneg _))
    · have h5 : (1 + y) / (1 + C₀) ≤ 1 + x := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      calc (1 + x) ^ (β - l) ≤ ((1 + y) / (1 + C₀)) ^ (β - l) :=
            Real.rpow_le_rpow_of_nonpos (div_pos (by linarith) (by positivity)) h5 h4
        _ = _ := by
            rw [Real.div_rpow (by linarith) (by positivity), abs_of_nonpos h4,
              Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + C₀), div_eq_inv_mul]
  calc C₀ * x ^ (-l) * (1 + x) ^ β ≤ C₀ * (2 ^ l * (1 + x) ^ (-l)) * (1 + x) ^ β := by gcongr
    _ = C₀ * 2 ^ l * (1 + x) ^ (β - l) := by
        rw [sub_eq_add_neg, Real.rpow_add (by linarith : 0 < 1 + x)]; ring
    _ ≤ C₀ * 2 ^ l * ((1 + C₀) ^ |β - l| * (1 + y) ^ (β - l)) := by gcongr
    _ = _ := by ring

theorem avg_energy (b R s β C : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (hs : dm I + dm M < s) (hβ : 0 < β)
    (hβs : β < s - (dm I + dm M)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ ρ : Measure ((I ⊕ L) ⊕ M → ℝ), IsFiniteMeasure ρ →
      ρ (closedBall 0 R)ᶜ = 0 → Growth ρ s C →
      ∫⁻ D in closedBall (0 : I ⊕ M → L → ℝ) b, ∫⁻ ξ, ‖ft (ρ.map (TD D)) ξ‖ₑ ^ 2 *
        ENNReal.ofReal ((1 + ‖ξ‖) ^ β) ≤ ENNReal.ofReal C₁ := by
  have hI0 : 0 ≤ dm I := Nat.cast_nonneg _
  have hM0 : 0 ≤ dm M := Nat.cast_nonneg _
  have hl0 : 0 ≤ dm L := Nat.cast_nonneg _
  obtain ⟨C₀, hC₀, h0⟩ := lintegral_dot_le (ι := I ⊕ M) (L := L) b hb
  obtain ⟨K, hK, hw⟩ := weight_shift (β := β) hC₀ hl0
  have hn : dm ((I ⊕ L) ⊕ M) = dm I + dm L + dm M := by simp [dm]
  obtain ⟨C₂, hC₂, h2⟩ := weighted_energy (ι := (I ⊕ L) ⊕ M) R s C (β - dm L) hC (by linarith)
    (by rw [hn]; linarith)
  obtain ⟨C₃, hC₃, h3⟩ := mass_le (ι := (I ⊕ L) ⊕ M) R s C hC
  set V : ℝ := (volume (closedBall (0 : I ⊕ M → L → ℝ) b)).toReal with hV
  have hVe : volume (closedBall (0 : I ⊕ M → L → ℝ) b) = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal (isCompact_closedBall _ _).measure_lt_top.ne).symm
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set W : ℝ := (volume (closedBall (0 : I ⊕ M → ℝ) 1)).toReal with hW
  have hWe : volume (closedBall (0 : I ⊕ M → ℝ) 1) = ENNReal.ofReal W :=
    (ENNReal.ofReal_toReal (isCompact_closedBall _ _).measure_lt_top.ne).symm
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  refine ⟨V * (C₃ ^ 2 * 2 ^ β) * W + K * C₂, by positivity, fun ρ hρf hρ hg ↦ ?_⟩
  let Φ : ((I ⊕ L) ⊕ M → ℝ) → ℝ≥0∞ := fun η ↦ ‖ft ρ η‖ₑ ^ 2
  have hΦ : Measurable Φ := (continuous_ft ρ).measurable.enorm.pow_const 2
  let dot : (I ⊕ M → L → ℝ) → (I ⊕ M → ℝ) → L → ℝ := fun D ξ l ↦ ∑ i, D i l * ξ i
  have hdot : Continuous fun p : (I ⊕ M → L → ℝ) × (I ⊕ M → ℝ) ↦ dot p.1 p.2 := by
    simp only [dot]; fun_prop
  have hft : ∀ D ξ, ‖ft (ρ.map (TD D)) ξ‖ₑ ^ 2 = Φ (mid ξ (-dot D ξ)) := fun D ξ ↦ by
    rw [ft_map_TD]; rfl
  simp only [hft]
  have hjm : Measurable (Function.uncurry fun (D : I ⊕ M → L → ℝ) (ξ : I ⊕ M → ℝ) ↦
      Φ (mid ξ (-dot D ξ)) * ENNReal.ofReal ((1 + ‖ξ‖) ^ β)) := by
    have h5 : Continuous fun p : (I ⊕ M → L → ℝ) × (I ⊕ M → ℝ) ↦
        (mid p.2 (-dot p.1 p.2) : (I ⊕ L) ⊕ M → ℝ) :=
      continuous_mid.comp (continuous_snd.prodMk hdot.neg)
    have h6 : Measurable fun p : (I ⊕ M → L → ℝ) × (I ⊕ M → ℝ) ↦ (1 + ‖p.2‖) ^ β := by fun_prop
    exact (hΦ.comp h5.measurable).mul h6.ennreal_ofReal
  rw [lintegral_lintegral_swap hjm.aemeasurable]
  let F : ((I ⊕ L) ⊕ M → ℝ) → ℝ≥0∞ := fun η ↦ Φ η * ENNReal.ofReal ((1 + ‖η‖) ^ (β - dm L))
  have hF : Measurable F := by
    have : Measurable fun η : (I ⊕ L) ⊕ M → ℝ ↦ (1 + ‖η‖) ^ (β - dm L) := by fun_prop
    exact hΦ.mul this.ennreal_ofReal
  have hpow : ∀ ξ : I ⊕ M → ℝ, ∫⁻ D in closedBall (0 : I ⊕ M → L → ℝ) b,
      Φ (mid ξ (-dot D ξ)) * ENNReal.ofReal ((1 + ‖ξ‖) ^ β) =
      (∫⁻ D in closedBall (0 : I ⊕ M → L → ℝ) b, Φ (mid ξ (-dot D ξ))) *
        ENNReal.ofReal ((1 + ‖ξ‖) ^ β) := fun ξ ↦ lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
  have hpt : ∀ ξ : I ⊕ M → ℝ, ∫⁻ D in closedBall (0 : I ⊕ M → L → ℝ) b,
      Φ (mid ξ (-dot D ξ)) * ENNReal.ofReal ((1 + ‖ξ‖) ^ β) ≤
      (closedBall (0 : I ⊕ M → ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (V * (C₃ ^ 2 * 2 ^ β))) ξ +
        ENNReal.ofReal K * ∫⁻ y : L → ℝ, F (mid ξ y) := by
    intro ξ
    rw [hpow]
    rcases le_or_gt ‖ξ‖ 1 with hx | hx
    · refine le_add_right ?_
      rw [indicator_of_mem (mem_closedBall_zero_iff.2 hx)]
      have h5 : ∀ η, Φ η ≤ ENNReal.ofReal (C₃ ^ 2) := fun η ↦ by
        simp only [Φ]
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
        refine (norm_ft_le ρ η).trans ?_
        exact ENNReal.toReal_le_of_le_ofReal hC₃.le (h3 ρ hρ hg)
      calc _ ≤ (∫⁻ _ in closedBall (0 : I ⊕ M → L → ℝ) b, ENNReal.ofReal (C₃ ^ 2)) *
            ENNReal.ofReal (2 ^ β) := by
            refine mul_le_mul' (lintegral_mono fun D ↦ h5 _) (ENNReal.ofReal_le_ofReal ?_)
            exact Real.rpow_le_rpow (by positivity) (by linarith) hβ.le
        _ = _ := by
            rw [setLIntegral_const, hVe, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    · refine le_add_left ?_
      have hξ : ξ ≠ 0 := norm_pos_iff.1 (by linarith)
      have h5 := h0 ξ hξ (fun y ↦ Φ (mid ξ (-y))) (hΦ.comp
        (continuous_mid.comp (continuous_const.prodMk continuous_neg)).measurable)
      calc _ ≤ ENNReal.ofReal (C₀ * ‖ξ‖ ^ (-dm L)) *
            (∫⁻ y in closedBall (0 : L → ℝ) (C₀ * ‖ξ‖), Φ (mid ξ (-y))) *
              ENNReal.ofReal ((1 + ‖ξ‖) ^ β) := mul_le_mul_left h5 _
        _ = ∫⁻ y in closedBall (0 : L → ℝ) (C₀ * ‖ξ‖),
            ENNReal.ofReal (C₀ * ‖ξ‖ ^ (-dm L) * (1 + ‖ξ‖) ^ β) * Φ (mid ξ (-y)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ENNReal.ofReal_mul (p := C₀ * ‖ξ‖ ^ (-dm L)) (by positivity)]
            ring
        _ ≤ ∫⁻ y in closedBall (0 : L → ℝ) (C₀ * ‖ξ‖), ENNReal.ofReal K * F (mid ξ (-y)) := by
            refine setLIntegral_mono' measurableSet_closedBall fun y hy ↦ ?_
            rw [mem_closedBall_zero_iff] at hy
            have h6 := hw ‖ξ‖ ‖(mid ξ (-y) : (I ⊕ L) ⊕ M → ℝ)‖ hx.le (norm_le_mid _ _)
              ((mid_le ξ (-y)).trans (max_le (by nlinarith [norm_nonneg ξ])
                (by rw [norm_neg]; nlinarith [norm_nonneg ξ])))
            refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal h6) _).trans (le_of_eq ?_)
            simp only [F]
            rw [ENNReal.ofReal_mul hK.le]; ring
        _ ≤ ∫⁻ y : L → ℝ, ENNReal.ofReal K * F (mid ξ (-y)) := setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal K * ∫⁻ y : L → ℝ, F (mid ξ (-y)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = _ := by rw [lintegral_neg_eq_self fun y : L → ℝ ↦ F (mid ξ y)]
  refine (lintegral_mono hpt).trans ?_
  have hm1 : Measurable ((closedBall (0 : I ⊕ M → ℝ) 1).indicator
      fun _ ↦ ENNReal.ofReal (V * (C₃ ^ 2 * 2 ^ β))) :=
    measurable_const.indicator measurableSet_closedBall
  rw [lintegral_add_left hm1, lintegral_indicator_const measurableSet_closedBall, hWe,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_mid F hF,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hK.le,
    ENNReal.ofReal_mul (p := V * (C₃ ^ 2 * 2 ^ β)) (by positivity)]
  exact add_le_add le_rfl (mul_le_mul_right (h2 ρ hρf hρ hg) _)

theorem joint_density (b : ℝ) (ρ : Measure ((I ⊕ L) ⊕ M → ℝ)) [IsFiniteMeasure ρ]
    (hac : ∀ᵐ D ∂(volume.restrict (closedBall (0 : I ⊕ M → L → ℝ) b)), ρ.map (TD D) ≪ volume) :
    ∃ g : (I ⊕ M → L → ℝ) × (I ⊕ M → ℝ) → ℝ≥0∞, Measurable g ∧
      ∀ᵐ D ∂(volume.restrict (closedBall (0 : I ⊕ M → L → ℝ) b)),
        ρ.map (TD D) = volume.withDensity fun w ↦ g (D, w) := by
  -- the images as a kernel
  let T : (I ⊕ M → L → ℝ) × ((I ⊕ L) ⊕ M → ℝ) → I ⊕ M → ℝ := fun p ↦ TD p.1 p.2
  have hT : Measurable T := continuous_TD₂.measurable
  let κ₀ : Kernel (I ⊕ M → L → ℝ) (I ⊕ M → ℝ) :=
    (Kernel.id ×ₖ Kernel.const (I ⊕ M → L → ℝ) ρ).map T
  have hκ : ∀ D, κ₀ D = ρ.map (TD D) := fun D ↦ by
    simp only [κ₀]
    rw [Kernel.map_apply _ hT, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hT measurable_prodMk_left]
    rfl
  have hκf : IsFiniteKernel κ₀ := Kernel.IsFiniteKernel.map _ _
  obtain ⟨ν, hν, h3, h4⟩ :=
    exists_isFiniteMeasure_absolutelyContinuous (volume : Measure (I ⊕ M → ℝ))
  let η : Kernel (I ⊕ M → L → ℝ) (I ⊕ M → ℝ) := Kernel.const _ ν
  refine ⟨fun p ↦ Kernel.rnDeriv κ₀ η p.1 p.2 * ν.rnDeriv volume p.2,
    (Kernel.measurable_rnDeriv κ₀ η).mul ((Measure.measurable_rnDeriv ν volume).comp measurable_snd),
    hac.mono fun D hD ↦ ?_⟩
  have h5 : κ₀ D ≪ η D := by rw [hκ, Kernel.const_apply]; exact hD.trans h3
  have e1 : κ₀ D = ν.withDensity (Kernel.rnDeriv κ₀ η D) := by
    have h6 := Kernel.withDensity_rnDeriv_eq h5
    rw [Kernel.withDensity_apply _ (Kernel.measurable_rnDeriv _ _), Kernel.const_apply] at h6
    exact h6.symm
  have e2 : ν = (volume : Measure (I ⊕ M → ℝ)).withDensity (ν.rnDeriv volume) :=
    (Measure.withDensity_rnDeriv_eq ν volume h4).symm
  rw [← hκ, e1]
  nth_rewrite 1 [e2]
  rw [← withDensity_mul _ (Measure.measurable_rnDeriv ν volume)
    (Kernel.measurable_rnDeriv_right _ _ D)]
  congr 1
  funext x
  exact mul_comm _ _

end NullSec
