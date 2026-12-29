-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Smooth

/-!
# Measures with square integrable Fourier transform

Such a measure has a density, and Plancherel's identity holds for every integrable density.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

private theorem sq_le_imp {a c : ℝ≥0∞} (h : a ^ 2 ≤ c ^ 2) : a ≤ c := by
  rw [← ENNReal.rpow_le_rpow_iff (z := 2) two_pos, ENNReal.rpow_two, ENNReal.rpow_two]
  exact h

private theorem half_sq (H : ℝ≥0∞) : (H ^ (1 / 2 : ℝ)) ^ 2 = H := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The dual bound for smooth functions with compact support. -/
private theorem dual_smooth (ν₁ ν₂ : Measure (ι → ℝ)) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (χ : (ι → ℝ) → ℂ) (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hc : HasCompactSupport χ) :
    ‖∫ x, χ x ∂ν₁ - ∫ x, χ x ∂ν₂‖ₑ ≤
      (∫⁻ ξ, ‖ft ν₁ ξ - ft ν₂ ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) * eLpNorm χ 2 volume := by
  obtain ⟨Φ, hΦc, hΦd, hΦ1, hΦ2⟩ := bump_fourier χ hs hc
  obtain ⟨C, -, hdec⟩ := hΦd (Fintype.card ι + 1)
  have hΦi : Integrable Φ := integrable_of_decay hΦc (by omega) hdec
  have hint : ∀ ν : Measure (ι → ℝ), IsFiniteMeasure ν →
      ∫ x, χ x ∂ν = ∫ η, Φ η * ft ν (0 - η) := by
    intro ν _
    rw [← integral_inverse ν Φ hΦi 0]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [← hΦ2 x]
    simp
  have hbd : ∀ ν : Measure (ι → ℝ), IsFiniteMeasure ν → Integrable fun η ↦ Φ η * ft ν (0 - η) := by
    intro ν _
    refine hΦi.mul_bdd (c := (ν univ).toReal)
      ((continuous_ft ν).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun η ↦ norm_ft_le ν _)
  have hχi : Integrable χ := hs.continuous.integrable_of_hasCompactSupport hc
  have hχ2 : MemLp χ 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
  have hpl : ∫⁻ η, ‖Φ η‖ₑ ^ 2 = eLpNorm χ 2 volume ^ 2 := by
    rw [eLpNorm_two_sq _ _ hs.continuous.aestronglyMeasurable, ← plancherel_ff χ hχi hχ2]
    exact lintegral_congr fun η ↦ by rw [hΦ1 η]
  have hm : Measurable fun η ↦ ‖ft ν₁ (0 - η) - ft ν₂ (0 - η)‖ₑ :=
    (((continuous_ft ν₁).comp (continuous_const.sub continuous_id)).sub
      ((continuous_ft ν₂).comp (continuous_const.sub continuous_id))).measurable.enorm
  refine sq_le_imp ?_
  rw [hint ν₁ inferInstance, hint ν₂ inferInstance,
    ← integral_sub (hbd ν₁ inferInstance) (hbd ν₂ inferInstance), mul_pow, half_sq, ← hpl]
  calc _ ≤ (∫⁻ η, ‖Φ η‖ₑ * ‖ft ν₁ (0 - η) - ft ν₂ (0 - η)‖ₑ) ^ 2 := by
        gcongr
        refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun η ↦ ?_)
        rw [← mul_sub, enorm_mul]
    _ ≤ (∫⁻ η, ‖Φ η‖ₑ ^ 2) * ∫⁻ η, ‖ft ν₁ (0 - η) - ft ν₂ (0 - η)‖ₑ ^ 2 :=
        cs_lintegral _ hΦc.measurable.enorm.aemeasurable hm.aemeasurable
    _ = _ := by
        rw [lintegral_sub_left_eq_self (fun ξ ↦ ‖ft ν₁ ξ - ft ν₂ ξ‖ₑ ^ 2) 0, mul_comm]

private theorem integral_le_two (ν : Measure (ι → ℝ)) [IsFiniteMeasure ν] (f : (ι → ℝ) → ℂ)
    (hf : AEStronglyMeasurable f ν) :
    ‖∫ x, f x ∂ν‖ₑ ≤ eLpNorm f 2 ν * ν univ ^ (1 / 2 : ℝ) := by
  have h1 : ‖∫ x, f x ∂ν‖ₑ ≤ eLpNorm f 1 ν := by
    rw [eLpNorm_one_eq_lintegral_enorm hf]
    exact enorm_integral_le_lintegral_enorm _
  refine h1.trans ((eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hf).trans (le_of_eq ?_))
  norm_num

theorem dual_bound (ν₁ ν₂ : Measure (ι → ℝ)) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hfin : ∫⁻ ξ, ‖ft ν₁ ξ - ft ν₂ ξ‖ₑ ^ 2 ≠ ∞) (h : (ι → ℝ) → ℝ) (hm : Measurable h) (B R : ℝ)
    (hB : ∀ x, |h x| ≤ B) (hR : ∀ x, x ∉ closedBall 0 R → h x = 0) :
    ENNReal.ofReal (|∫ x, h x ∂ν₁ - ∫ x, h x ∂ν₂| ^ 2) ≤
      (∫⁻ ξ, ‖ft ν₁ ξ - ft ν₂ ξ‖ₑ ^ 2) * ∫⁻ x, ENNReal.ofReal (h x ^ 2) := by
  set H : ℝ≥0∞ := ∫⁻ ξ, ‖ft ν₁ ξ - ft ν₂ ξ‖ₑ ^ 2 with hH
  set lam : Measure (ι → ℝ) := ν₁ + ν₂ + volume with hlam
  have hl1 : ν₁ ≤ lam := (Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)
  have hl2 : ν₂ ≤ lam := (Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)
  have hl3 : volume ≤ lam := Measure.le_add_left le_rfl
  have hloc : IsFiniteMeasureOnCompacts lam := ⟨fun K hK ↦ by
    rw [hlam, Measure.add_apply, Measure.add_apply]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, measure_lt_top _ _⟩,
      hK.measure_lt_top⟩⟩
  set hc : (ι → ℝ) → ℂ := fun x ↦ (h x : ℂ) with hhc
  have hcm : Measurable hc := Complex.measurable_ofReal.comp hm
  have hmem : MemLp hc 2 lam := by
    have h1 : MemLp ((closedBall (0 : ι → ℝ) R).indicator fun _ ↦ B) 2 lam :=
      memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet B
        (Or.inr (isCompact_closedBall _ _).measure_lt_top.ne)
    refine h1.mono hcm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ closedBall (0 : ι → ℝ) R
    · rw [indicator_of_mem hx, hhc, Complex.norm_real]
      exact (hB x).trans (le_abs_self B)
    · rw [indicator_of_notMem hx]; simp only [hhc, hR x hx]; simp
  set C : ℝ≥0∞ := ν₁ univ ^ (1 / 2 : ℝ) + ν₂ univ ^ (1 / 2 : ℝ) + H ^ (1 / 2 : ℝ) with hC
  have hCfin : C ≠ ∞ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨?_, ?_⟩, ?_⟩
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin
  have hi : ∀ (ν : Measure (ι → ℝ)) [IsFiniteMeasure ν], ν ≤ lam → Integrable hc ν := fun ν _ hν ↦
    (hmem.mono_measure hν).integrable one_le_two
  have hstep : ∀ ε : ℝ, 0 < ε → ‖∫ x, hc x ∂ν₁ - ∫ x, hc x ∂ν₂‖ₑ ≤
      H ^ (1 / 2 : ℝ) * eLpNorm hc 2 volume + C * ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨g, hgc, hgs, hg⟩ := MemLp.exist_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      one_le_two hmem hε
    have hgm : ∀ ν : Measure (ι → ℝ), AEStronglyMeasurable (hc - g) ν := fun ν ↦
      hcm.aestronglyMeasurable.sub hgs.continuous.aestronglyMeasurable
    have hd : ∀ (ν : Measure (ι → ℝ)) [IsFiniteMeasure ν], ν ≤ lam →
        ‖∫ x, hc x ∂ν - ∫ x, g x ∂ν‖ₑ ≤ ENNReal.ofReal ε * ν univ ^ (1 / 2 : ℝ) := by
      intro ν _ hν
      rw [← integral_sub (hi ν hν) (hgs.continuous.integrable_of_hasCompactSupport hgc)]
      refine (integral_le_two ν (hc - g) (hgm ν)).trans ?_
      gcongr
      exact (eLpNorm_mono_measure _ hν).trans hg
    have hgn : eLpNorm g 2 volume ≤ eLpNorm hc 2 volume + ENNReal.ofReal ε := by
      have h1 : g = hc - (hc - g) := by simp
      calc eLpNorm g 2 volume = eLpNorm (hc - (hc - g)) 2 volume := by rw [← h1]
        _ ≤ eLpNorm hc 2 volume + eLpNorm (hc - g) 2 volume :=
            eLpNorm_sub_le one_le_two
        _ ≤ _ := by gcongr; exact (eLpNorm_mono_measure _ hl3).trans hg
    have hsplit : ∫ x, hc x ∂ν₁ - ∫ x, hc x ∂ν₂ = (∫ x, hc x ∂ν₁ - ∫ x, g x ∂ν₁) +
        (∫ x, g x ∂ν₁ - ∫ x, g x ∂ν₂) - (∫ x, hc x ∂ν₂ - ∫ x, g x ∂ν₂) := by ring
    rw [hsplit]
    calc _ ≤ ‖∫ x, hc x ∂ν₁ - ∫ x, g x ∂ν₁‖ₑ + ‖∫ x, g x ∂ν₁ - ∫ x, g x ∂ν₂‖ₑ +
          ‖∫ x, hc x ∂ν₂ - ∫ x, g x ∂ν₂‖ₑ :=
          enorm_sub_le.trans (by gcongr; exact enorm_add_le _ _)
      _ ≤ ENNReal.ofReal ε * ν₁ univ ^ (1 / 2 : ℝ) +
          H ^ (1 / 2 : ℝ) * (eLpNorm hc 2 volume + ENNReal.ofReal ε) +
          ENNReal.ofReal ε * ν₂ univ ^ (1 / 2 : ℝ) := by
          gcongr
          · exact hd ν₁ hl1
          · exact (dual_smooth ν₁ ν₂ g hgs hgc).trans (by gcongr)
          · exact hd ν₂ hl2
      _ = _ := by rw [hC]; ring
  have hlim : ‖∫ x, hc x ∂ν₁ - ∫ x, hc x ∂ν₂‖ₑ ≤ H ^ (1 / 2 : ℝ) * eLpNorm hc 2 volume := by
    have h1 : Tendsto (fun n : ℕ ↦ H ^ (1 / 2 : ℝ) * eLpNorm hc 2 volume +
        C * ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop
        (𝓝 (H ^ (1 / 2 : ℝ) * eLpNorm hc 2 volume + C * ENNReal.ofReal 0)) :=
      tendsto_const_nhds.add (ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat) (Or.inr hCfin))
    rw [ENNReal.ofReal_zero, mul_zero, add_zero] at h1
    exact ge_of_tendsto' h1 fun n ↦ hstep _ (by positivity)
  have e1 : ‖∫ x, hc x ∂ν₁ - ∫ x, hc x ∂ν₂‖ₑ ^ 2 =
      ENNReal.ofReal (|∫ x, h x ∂ν₁ - ∫ x, h x ∂ν₂| ^ 2) := by
    simp only [hhc, integral_complex_ofReal]
    rw [← Complex.ofReal_sub, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      ENNReal.ofReal_pow (abs_nonneg _)]
  have e2 : eLpNorm hc 2 volume ^ 2 = ∫⁻ x, ENNReal.ofReal (h x ^ 2) := by
    rw [eLpNorm_two_sq _ _ hcm.aestronglyMeasurable]
    refine lintegral_congr fun x ↦ ?_
    rw [hhc, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      sq_abs]
  rw [← e1, ← e2]
  calc _ ≤ (H ^ (1 / 2 : ℝ) * eLpNorm hc 2 volume) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, half_sq]

private theorem ft_zero (ξ : ι → ℝ) : ft (0 : Measure (ι → ℝ)) ξ = 0 := by
  rw [ft, integral_zero_measure]

/-- The dual bound for one measure, in terms of nonnegative functions. -/
private theorem dual_one (ρ : Measure (ι → ℝ)) [IsFiniteMeasure ρ] (hfin : ∫⁻ ξ, ‖ft ρ ξ‖ₑ ^ 2 ≠ ∞)
    (k : (ι → ℝ) → ℝ≥0∞) (hk : Measurable k) (B : ℝ≥0) (R : ℝ) (hB : ∀ x, k x ≤ B)
    (hR : ∀ x, x ∉ closedBall 0 R → k x = 0) :
    (∫⁻ x, k x ∂ρ) ^ 2 ≤ (∫⁻ ξ, ‖ft ρ ξ‖ₑ ^ 2) * ∫⁻ x, k x ^ 2 := by
  have hkt : ∀ x, k x ≠ ∞ := fun x ↦ ((hB x).trans_lt ENNReal.coe_lt_top).ne
  have h1 := dual_bound ρ 0 (by simpa only [ft_zero, sub_zero] using hfin) (fun x ↦ (k x).toReal)
    hk.ennreal_toReal B R (fun x ↦ by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_coe_of_le_coe (hB x)) (fun x hx ↦ by simp [hR x hx])
  simp only [ft_zero, sub_zero, integral_zero_measure] at h1
  have h2 : ∫⁻ x, k x ∂ρ ≠ ∞ := by
    refine ((lintegral_mono hB).trans_lt ?_).ne
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
  rw [integral_toReal hk.aemeasurable (ae_of_all _ fun x ↦ (hkt x).lt_top),
    abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal h2] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hkt x)]

theorem ac_of_ft (ρ : Measure (ι → ℝ)) [IsFiniteMeasure ρ] (hfin : ∫⁻ ξ, ‖ft ρ ξ‖ₑ ^ 2 ≠ ∞) :
    ρ ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 ↦ ?_
  have hU : N = ⋃ n : ℕ, N ∩ closedBall (0 : ι → ℝ) n := by
    rw [← inter_iUnion, iUnion_closedBall_nat, inter_univ]
  rw [hU]
  refine measure_iUnion_null fun n ↦ ?_
  have hm : MeasurableSet (N ∩ closedBall (0 : ι → ℝ) n) := hN.inter measurableSet_closedBall
  have h1 := dual_one ρ hfin ((N ∩ closedBall (0 : ι → ℝ) n).indicator 1)
    (measurable_one.indicator hm) 1 n (fun x ↦ indicator_le_self' (fun _ _ ↦ bot_le) x)
    (fun x hx ↦ indicator_of_notMem
      (show x ∉ N ∩ closedBall (0 : ι → ℝ) n from fun h ↦ hx h.2) _)
  have h2 : ∫⁻ x, ((N ∩ closedBall (0 : ι → ℝ) n).indicator (1 : (ι → ℝ) → ℝ≥0∞) x) ^ 2 = 0 := by
    have h3 : ∀ x, ((N ∩ closedBall (0 : ι → ℝ) n).indicator (1 : (ι → ℝ) → ℝ≥0∞) x) ^ 2 =
        (N ∩ closedBall (0 : ι → ℝ) n).indicator 1 x := fun x ↦ by
      by_cases hx : x ∈ N ∩ closedBall (0 : ι → ℝ) n
      · rw [indicator_of_mem hx]; simp
      · rw [indicator_of_notMem hx]; simp
    simp only [h3]
    rw [lintegral_indicator_one hm]
    exact measure_mono_null inter_subset_left h0
  rw [lintegral_indicator_one hm, h2, mul_zero] at h1
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 bot_le)

theorem plancherel_withDensity (g : (ι → ℝ) → ℝ≥0∞) (hg : Measurable g) (h1 : ∫⁻ x, g x ≠ ∞) :
    ∫⁻ ξ, ‖ft (volume.withDensity g) ξ‖ₑ ^ 2 = ∫⁻ x, g x ^ 2 := by
  have hgfin : ∀ᵐ x, g x < ∞ := ae_lt_top hg h1
  have hsq : ∫⁻ x, ‖((g x).toReal : ℂ)‖ₑ ^ 2 = ∫⁻ x, g x ^ 2 := by
    refine lintegral_congr_ae (hgfin.mono fun x hx ↦ ?_)
    simp only
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hx.ne]
  have hum : Measurable fun x ↦ ((g x).toReal : ℂ) := Complex.measurable_ofReal.comp hg.ennreal_toReal
  by_cases h2 : ∫⁻ x, g x ^ 2 = ∞
  · by_contra hne
    rw [h2] at hne
    have hfinm : IsFiniteMeasure ((volume : Measure (ι → ℝ)).withDensity g) :=
      isFiniteMeasure_withDensity h1
    set H : ℝ≥0∞ := ∫⁻ ξ, ‖ft (volume.withDensity g) ξ‖ₑ ^ 2 with hH
    let k : ℕ → (ι → ℝ) → ℝ≥0∞ := fun n ↦ (closedBall 0 n).indicator fun x ↦ min (g x) n
    have hk : ∀ n, Measurable (k n) := fun n ↦
      (hg.min measurable_const).indicator measurableSet_closedBall
    have hkn : ∀ n x, k n x ≤ n := fun n x ↦
      (indicator_le_self' (fun _ _ ↦ bot_le) x).trans (min_le_right _ _)
    have hkg : ∀ n x, k n x ≤ g x := fun n x ↦
      (indicator_le_self' (fun _ _ ↦ bot_le) x).trans (min_le_left _ _)
    have hle : ∀ n, ∫⁻ x, k n x ^ 2 ≤ H := by
      intro n
      set J : ℝ≥0∞ := ∫⁻ x, k n x ^ 2 with hJ
      have h3 := dual_one (volume.withDensity g) hne (k n) (hk n) n n
        (by simpa using hkn n) (fun x hx ↦ indicator_of_notMem hx _)
      have h4 : J ≤ ∫⁻ x, k n x ∂(volume.withDensity g) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hg (hk n)]
        refine lintegral_mono fun x ↦ ?_
        rw [Pi.mul_apply, sq]
        gcongr
        exact hkg n x
      have h5 : J * J ≤ H * J := by
        rw [← sq]
        exact (pow_le_pow_left' h4 2).trans h3
      have hJt : J ≠ ∞ := by
        have h6 : J ≤ ∫⁻ x, (closedBall (0 : ι → ℝ) n).indicator (fun _ ↦ (n : ℝ≥0∞) ^ 2) x := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ closedBall (0 : ι → ℝ) n
          · rw [indicator_of_mem hx]; exact pow_le_pow_left' (hkn n x) 2
          · rw [show k n x = 0 from indicator_of_notMem hx _]; simp
        refine (h6.trans_lt ?_).ne
        rw [lintegral_indicator_const measurableSet_closedBall]
        exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.natCast_lt_top n))
          (isCompact_closedBall _ _).measure_lt_top
      rcases eq_or_ne J 0 with h7 | h7
      · rw [h7]; exact bot_le
      · exact (ENNReal.mul_le_mul_iff_left h7 hJt).1 h5
    have hmono : ∀ x, Monotone fun n ↦ k n x ^ 2 := by
      intro x n n' hn
      refine pow_le_pow_left' ?_ 2
      have hn' : (n : ℝ) ≤ n' := by exact_mod_cast hn
      by_cases hx : x ∈ closedBall (0 : ι → ℝ) n
      · rw [show k n x = min (g x) n from indicator_of_mem hx _,
          show k n' x = min (g x) n' from
            indicator_of_mem (closedBall_subset_closedBall hn' hx) _]
        exact min_le_min le_rfl (by exact_mod_cast hn)
      · rw [show k n x = 0 from indicator_of_notMem hx _]; exact bot_le
    have hsup : ∫⁻ x, g x ^ 2 = ⨆ n, ∫⁻ x, k n x ^ 2 := by
      rw [← lintegral_iSup (fun n ↦ (hk n).pow_const 2) fun n n' hn x ↦ hmono x hn]
      refine lintegral_congr_ae (hgfin.mono fun x hx ↦ ?_)
      refine le_antisymm ?_ (iSup_le fun n ↦ pow_le_pow_left' (hkg n x) 2)
      obtain ⟨n₁, hn₁⟩ := ENNReal.exists_nat_gt hx.ne
      obtain ⟨n₂, hn₂⟩ := exists_nat_ge ‖x‖
      refine le_iSup_of_le (max n₁ n₂) (pow_le_pow_left' ?_ 2)
      have hx2 : x ∈ closedBall (0 : ι → ℝ) (max n₁ n₂ : ℕ) := by
        rw [mem_closedBall_zero_iff]
        exact hn₂.trans (by exact_mod_cast le_max_right _ _)
      rw [show k (max n₁ n₂) x = min (g x) (max n₁ n₂ : ℕ) from indicator_of_mem hx2 _]
      exact le_min le_rfl (hn₁.le.trans (by exact_mod_cast le_max_left _ _))
    exact hne (le_antisymm le_top (by rw [← h2, hsup]; exact iSup_le hle))
  · have hi : Integrable fun x ↦ ((g x).toReal : ℂ) := (integrable_toReal_of_lintegral_ne_top
      hg.aemeasurable h1).ofReal
    have hmem : MemLp (fun x ↦ ((g x).toReal : ℂ)) 2 volume := by
      have h3 := eLpNorm_two_sq volume (fun x ↦ ((g x).toReal : ℂ)) hum.aestronglyMeasurable
      rw [hsq] at h3
      refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 fun h4 ↦ h2 ?_)
      rw [← h3, h4]
      simp
    rw [← hsq, ← plancherel_ff _ hi hmem]
    exact lintegral_congr fun ξ ↦ by rw [ft_withDensity g hg h1]

end NullSec
