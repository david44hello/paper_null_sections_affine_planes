-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Strip
public import NullSections.Dual
public import NullSections.Flag

/-!
# Smooth pieces of a bounded function

Mollification with a kernel whose Fourier transform has compact support, and averages along planes.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

/-- Mollification at scale `2⁻ⁱ`. -/
noncomputable def mol (Ψ : (ι → ℝ) → ℂ) (i : ℕ) (h : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℂ :=
  ∫ z, (((2 : ℝ) ^ (i * dm ι) : ℝ) : ℂ) * Ψ (fun j ↦ 2 ^ i * (y j - z j)) * (h z : ℂ)

/-- The average of `f` over a ball of radius `a` in the plane through `y` parallel to the graph of `X`. -/
noncomputable def planeAvg (χ : (I → ℝ) → ℝ) (a : ℝ) (X : M → I → ℝ) (f : (I ⊕ M → ℝ) → ℂ)
    (y : I ⊕ M → ℝ) : ℂ :=
  ∫ v, (χ v : ℂ) * f (y + up X (a • v))

/-- A smooth probability density on the unit ball. -/
def IsBump (χ : (I → ℝ) → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ (∀ v, 0 ≤ χ v) ∧ (∀ v, v ∉ closedBall 0 1 → χ v = 0) ∧ ∫ v, χ v = 1

theorem exists_bump : ∃ χ : (I → ℝ) → ℝ, IsBump χ := by
  let f : ContDiffBump (0 : I → ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨f.normed volume, f.contDiff_normed, f.nonneg_normed, fun v hv ↦ ?_, f.integral_normed⟩
  have h1 : v ∉ Function.support (f.normed volume) := by
    rw [f.support_normed_eq]
    exact fun h ↦ hv (ball_subset_closedBall h)
  exact Function.notMem_support.1 h1

/-- The kernel of `mol`, rescaled. -/
private noncomputable def ker (Ψ : (ι → ℝ) → ℂ) (i : ℕ) (w : ι → ℝ) : ℂ :=
  (((2 : ℝ) ^ (i * dm ι) : ℝ) : ℂ) * Ψ ((2 : ℝ) ^ i • w)

private theorem mol_eq (Ψ : (ι → ℝ) → ℂ) (i : ℕ) (h : (ι → ℝ) → ℝ) (y : ι → ℝ) :
    mol Ψ i h y = ∫ z, ker Ψ i (y - z) * (h z : ℂ) := by
  unfold mol ker
  rfl

private theorem continuous_ker {Ψ : (ι → ℝ) → ℂ} (hΨ : Continuous Ψ) (i : ℕ) :
    Continuous (ker Ψ i) := by
  unfold ker
  exact continuous_const.mul (hΨ.comp (continuous_const_smul _))

private theorem lintegral_ker (Ψ : (ι → ℝ) → ℂ) (i : ℕ) :
    ∫⁻ w, ‖ker Ψ i w‖ₑ = ∫⁻ w, ‖Ψ w‖ₑ := by
  have hs : (0 : ℝ) < 2 ^ i := by positivity
  have h1 := lintegral_affine (0 : ι → ℝ) hs fun w ↦ ‖Ψ w‖ₑ
  simp only [zero_add] at h1
  have h2 : ∀ w, ‖ker Ψ i w‖ₑ =
      ENNReal.ofReal ((2 : ℝ) ^ (i * dm ι)) * ‖Ψ ((2 : ℝ) ^ i • w)‖ₑ := fun w ↦ by
    rw [ker, enorm_mul, ← ofReal_norm (((2 : ℝ) ^ (i * dm ι) : ℝ) : ℂ), Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  simp only [h2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  have h3 : (2 : ℝ) ^ (i * dm ι) * (((2 : ℝ) ^ i) ^ Fintype.card ι)⁻¹ = 1 := by
    rw [Real.rpow_mul two_pos.le, Real.rpow_natCast, Real.rpow_natCast]
    exact mul_inv_cancel₀ (by positivity)
  rw [h3, ENNReal.ofReal_one, one_mul]

/-- The transform of a bounded function with bounded support. -/
private noncomputable def hat (h : (ι → ℝ) → ℝ) : (ι → ℝ) → ℂ :=
  ft (volume.withDensity fun y ↦ ENNReal.ofReal (h y))

/-- The standing assumptions on the function. -/
private structure Good (h : (ι → ℝ) → ℝ) (R : ℝ) : Prop where
  meas : Measurable h
  nonneg : ∀ y, 0 ≤ h y
  le_one : ∀ y, h y ≤ 1
  supp : ∀ y, y ∉ closedBall 0 R → h y = 0

private theorem Good.integrable {h : (ι → ℝ) → ℝ} {R : ℝ} (hh : Good h R) :
    Integrable fun z ↦ (h z : ℂ) := by
  have h1 : Integrable ((closedBall (0 : ι → ℝ) R).indicator fun _ ↦ (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  refine h1.mono' (Complex.measurable_ofReal.comp hh.meas).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (hh.nonneg z)]
  by_cases hz : z ∈ closedBall (0 : ι → ℝ) R
  · rw [indicator_of_mem hz]; exact hh.le_one z
  · rw [indicator_of_notMem hz, hh.supp z hz]

private theorem Good.memLp {h : (ι → ℝ) → ℝ} {R : ℝ} (hh : Good h R) :
    MemLp (fun z ↦ (h z : ℂ)) 2 volume := by
  have h1 : MemLp ((closedBall (0 : ι → ℝ) R).indicator fun _ ↦ (1 : ℝ)) 2 volume :=
    memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet 1
      (Or.inr (isCompact_closedBall _ _).measure_lt_top.ne)
  refine h1.mono (Complex.measurable_ofReal.comp hh.meas).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (hh.nonneg z)]
  by_cases hz : z ∈ closedBall (0 : ι → ℝ) R
  · rw [indicator_of_mem hz]; simpa using hh.le_one z
  · rw [indicator_of_notMem hz, hh.supp z hz]; simp

private theorem Good.fin {h : (ι → ℝ) → ℝ} {R : ℝ} (hh : Good h R) :
    ∫⁻ y, ENNReal.ofReal (h y) ≠ ∞ := by
  have h1 := hh.integrable.2
  rw [hasFiniteIntegral_iff_norm] at h1
  refine ne_top_of_le_ne_top h1.ne (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_)
  rw [Complex.norm_real]
  exact Real.le_norm_self _

private theorem Good.hat_eq {h : (ι → ℝ) → ℝ} {R : ℝ} (hh : Good h R) (ξ : ι → ℝ) :
    hat h ξ = ∫ x, (h x : ℂ) *
      Complex.exp (((-(2 * Real.pi * ∑ i, x i * ξ i) : ℝ) : ℂ) * Complex.I) := by
  rw [hat, ft_withDensity _ hh.meas.ennreal_ofReal hh.fin]
  simp only [fun x ↦ ENNReal.toReal_ofReal (hh.nonneg x)]

private theorem Good.continuous_hat {h : (ι → ℝ) → ℝ} {R : ℝ} (hh : Good h R) :
    Continuous (hat h) := by
  have : IsFiniteMeasure ((volume : Measure (ι → ℝ)).withDensity fun y ↦ ENNReal.ofReal (h y)) :=
    isFiniteMeasure_withDensity hh.fin
  exact continuous_ft _

private theorem Good.hat_bdd {h : (ι → ℝ) → ℝ} {R : ℝ} (hh : Good h R) :
    ∃ c : ℝ, ∀ ξ, ‖hat h ξ‖ ≤ c := by
  have : IsFiniteMeasure ((volume : Measure (ι → ℝ)).withDensity fun y ↦ ENNReal.ofReal (h y)) :=
    isFiniteMeasure_withDensity hh.fin
  exact ⟨_, norm_ft_le _⟩

/-- The mollification on the Fourier side. -/
private theorem Good.mol_fourier {h : (ι → ℝ) → ℝ} {R : ℝ} (hh : Good h R) {χ Ψ : (ι → ℝ) → ℂ}
    (hχ : Continuous χ) (hχi : Integrable χ)
    (hΨ : ∀ y, Ψ y = ∫ ξ, χ ξ * Complex.exp (((2 * Real.pi * ∑ j, y j * ξ j : ℝ) : ℂ) * Complex.I))
    (i : ℕ) (y : ι → ℝ) : mol Ψ i h y = ∫ ξ, χ ((2 : ℝ)⁻¹ ^ i • ξ) * hat h ξ *
      Complex.exp (((2 * Real.pi * ∑ j, y j * ξ j : ℝ) : ℂ) * Complex.I) := by
  have hs : (0 : ℝ) < (2 : ℝ)⁻¹ ^ i := by positivity
  have hst : (2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ i = 1 := by rw [← mul_pow]; norm_num
  -- the kernel as an integral over the rescaled frequencies
  have hker : ∀ w : ι → ℝ, ker Ψ i w = ∫ ξ, χ ((2 : ℝ)⁻¹ ^ i • ξ) *
      Complex.exp (((2 * Real.pi * ∑ j, w j * ξ j : ℝ) : ℂ) * Complex.I) := by
    intro w
    have h1 := Measure.integral_comp_smul (volume : Measure (ι → ℝ))
      (fun ξ ↦ χ ξ * Complex.exp (((2 * Real.pi * ∑ j, ((2 : ℝ) ^ i • w) j * ξ j : ℝ) : ℂ) *
        Complex.I)) ((2 : ℝ)⁻¹ ^ i)
    rw [Module.finrank_fintype_fun_eq_card, abs_of_pos (by positivity)] at h1
    have h2 : ∀ ξ : ι → ℝ, ∑ j, ((2 : ℝ) ^ i • w) j * ((2 : ℝ)⁻¹ ^ i • ξ) j = ∑ j, w j * ξ j :=
      fun ξ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]
        calc _ = ((2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ i) * (w j * ξ j) := by ring
          _ = _ := by rw [hst, one_mul]
    simp only [h2] at h1
    rw [h1, ker, hΨ, Complex.real_smul]
    congr 2
    rw [Real.rpow_mul two_pos.le, Real.rpow_natCast, Real.rpow_natCast, ← inv_pow, ← inv_pow, inv_inv]
  have hci : Integrable fun ξ ↦ χ ((2 : ℝ)⁻¹ ^ i • ξ) := hχi.comp_smul hs.ne'
  let F : (ι → ℝ) → (ι → ℝ) → ℂ := fun z ξ ↦ χ ((2 : ℝ)⁻¹ ^ i • ξ) *
    Complex.exp (((2 * Real.pi * ∑ j, (y - z) j * ξ j : ℝ) : ℂ) * Complex.I) * (h z : ℂ)
  have hFi : Integrable (Function.uncurry F) (volume.prod volume) := by
    have h3 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦ (h p.1 : ℂ) * χ ((2 : ℝ)⁻¹ ^ i • p.2))
      (volume.prod volume) := hh.integrable.mul_prod hci
    have h4 : Continuous fun p : (ι → ℝ) × (ι → ℝ) ↦
        Complex.exp (((2 * Real.pi * ∑ j, (y - p.1) j * p.2 j : ℝ) : ℂ) * Complex.I) := by
      simp only [Pi.sub_apply]; fun_prop
    have h5 := h3.mul_bdd (c := 1) h4.aestronglyMeasurable
      (ae_of_all _ fun p ↦ (Complex.norm_exp_ofReal_mul_I _).le)
    refine h5.congr (ae_of_all _ fun p ↦ ?_)
    simp only [Function.uncurry, F]
    ring
  rw [mol_eq]
  simp only [hker]
  have e1 : ∀ z, (∫ ξ, χ ((2 : ℝ)⁻¹ ^ i • ξ) *
      Complex.exp (((2 * Real.pi * ∑ j, (y - z) j * ξ j : ℝ) : ℂ) * Complex.I)) * (h z : ℂ) =
      ∫ ξ, F z ξ := fun z ↦ (integral_mul_const _ _).symm
  simp only [e1]
  rw [integral_integral_swap hFi]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only
  rw [hh.hat_eq ξ, mul_assoc, ← integral_mul_const, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [F]
  rw [mul_assoc, mul_assoc]
  congr 1
  rw [mul_comm, mul_assoc]
  congr 1
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  congr 3
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

private theorem Good.mol_bdd {h : (ι → ℝ) → ℝ} {R : ℝ} (hh : Good h R) {Ψ : (ι → ℝ) → ℂ}
    (hΨi : Integrable Ψ) (i : ℕ) (y : ι → ℝ) : ‖mol Ψ i h y‖ ≤ ∫ w, ‖Ψ w‖ := by
  have hfin : ∫⁻ w, ‖Ψ w‖ₑ ≠ ∞ := hΨi.2.ne
  have h1 : ‖mol Ψ i h y‖ₑ ≤ ∫⁻ w, ‖Ψ w‖ₑ := by
    rw [mol_eq, ← lintegral_ker Ψ i, ← lintegral_sub_left_eq_self (fun w ↦ ‖ker Ψ i w‖ₑ) y]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z ↦ ?_)
    rw [enorm_mul]
    have h2 : ‖(h z : ℂ)‖ₑ ≤ 1 := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hh.nonneg z), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hh.le_one z)
    exact (mul_le_mul_right h2 _).trans (mul_one _).le
  rw [integral_norm_eq_lintegral_enorm hΨi.aestronglyMeasurable, ← toReal_enorm]
  exact ENNReal.toReal_mono hfin h1

/-- Off a closed set that carries the function the mollifications tend to zero. -/
private theorem Good.mol_off {h : (ι → ℝ) → ℝ} {R : ℝ} (hh : Good h R) {Ψ : (ι → ℝ) → ℂ}
    (hΨc : Continuous Ψ) (hΨi : Integrable Ψ) {F : Set (ι → ℝ)} (hF : IsClosed F)
    (hhF : ∀ y, y ∉ F → h y = 0) {y : ι → ℝ} (hy : y ∉ F) :
    Tendsto (fun i ↦ mol Ψ i h y) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl y hy
  let T : ℕ → (ι → ℝ) → ℝ≥0∞ := fun i ↦ {w | (2 : ℝ) ^ i * δ ≤ ‖w‖}.indicator fun w ↦ ‖Ψ w‖ₑ
  have hTm : ∀ i, MeasurableSet {w : ι → ℝ | (2 : ℝ) ^ i * δ ≤ ‖w‖} := fun i ↦
    measurableSet_le measurable_const measurable_norm
  have hbound : ∀ i, ‖mol Ψ i h y‖ₑ ≤ ∫⁻ w, T i w := by
    intro i
    have hs : (0 : ℝ) < 2 ^ i := by positivity
    let k : (ι → ℝ) → ℂ := fun w ↦ if δ ≤ ‖w‖ then ker Ψ i w else 0
    have h1 : ∀ z, ker Ψ i (y - z) * (h z : ℂ) = k (y - z) * (h z : ℂ) := by
      intro z
      by_cases hz : δ ≤ ‖y - z‖
      · simp only [k, if_pos hz]
      · have h2 : z ∈ ball y δ := by rw [mem_ball, dist_comm, dist_eq_norm]; exact not_le.1 hz
        rw [hhF z (hball h2)]; simp
    have h3 : ∫⁻ w, ‖k w‖ₑ = ∫⁻ w, T i w := by
      have h4 : ∀ w, ‖k w‖ₑ = ENNReal.ofReal ((2 : ℝ) ^ (i * dm ι)) * T i ((2 : ℝ) ^ i • w) := by
        intro w
        have h5 : (2 : ℝ) ^ i * δ ≤ ‖(2 : ℝ) ^ i • w‖ ↔ δ ≤ ‖w‖ := by
          rw [norm_smul, Real.norm_of_nonneg hs.le]
          exact mul_le_mul_iff_right₀ hs
        by_cases hw : δ ≤ ‖w‖
        · simp only [k, if_pos hw, T]
          rw [indicator_of_mem (show (2 : ℝ) ^ i • w ∈ {w | (2 : ℝ) ^ i * δ ≤ ‖w‖} from h5.2 hw),
            ker, enorm_mul, ← ofReal_norm (((2 : ℝ) ^ (i * dm ι) : ℝ) : ℂ), Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
        · simp only [k, if_neg hw, T]
          rw [indicator_of_notMem
            (show (2 : ℝ) ^ i • w ∉ {w | (2 : ℝ) ^ i * δ ≤ ‖w‖} from fun h ↦ hw (h5.1 h))]
          simp
      have h6 := lintegral_affine (0 : ι → ℝ) hs (T i)
      simp only [zero_add] at h6
      simp only [h4]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h6, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
      have h7 : (2 : ℝ) ^ (i * dm ι) * (((2 : ℝ) ^ i) ^ Fintype.card ι)⁻¹ = 1 := by
        rw [Real.rpow_mul two_pos.le, Real.rpow_natCast, Real.rpow_natCast]
        exact mul_inv_cancel₀ (by positivity)
      rw [h7, ENNReal.ofReal_one, one_mul]
    rw [mol_eq, ← h3, ← lintegral_sub_left_eq_self (fun w ↦ ‖k w‖ₑ) y]
    simp only [h1]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z ↦ ?_)
    rw [enorm_mul]
    have h2 : ‖(h z : ℂ)‖ₑ ≤ 1 := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hh.nonneg z), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hh.le_one z)
    exact (mul_le_mul_right h2 _).trans (mul_one _).le
  have hlim : Tendsto (fun i ↦ ∫⁻ w, T i w) atTop (𝓝 (∫⁻ _ : ι → ℝ, 0)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun w ↦ ‖Ψ w‖ₑ)
      (fun i ↦ hΨc.measurable.enorm.indicator (hTm i))
      (fun i ↦ ae_of_all _ fun w ↦ indicator_le_self' (fun _ _ ↦ bot_le) w) hΨi.2.ne
      (ae_of_all _ fun w ↦ ?_)
    have h1 : ∀ᶠ i : ℕ in atTop, ‖w‖ < (2 : ℝ) ^ i * δ :=
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hδ).eventually_gt_atTop _
    refine tendsto_const_nhds.congr' (h1.mono fun i hi ↦ ?_)
    exact (indicator_of_notMem (show w ∉ {w | (2 : ℝ) ^ i * δ ≤ ‖w‖} from not_le.2 hi) _).symm
  rw [lintegral_zero] at hlim
  rw [tendsto_zero_iff_enorm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ bot_le) hbound

/-- A kernel whose translates move by at most a constant times the distance in `L¹`. -/
private def LipOne (Ψ : (ι → ℝ) → ℂ) (C : ℝ) : Prop :=
  ∀ v, ∫⁻ w, ‖Ψ (w + v) - Ψ w‖ₑ ≤ ENNReal.ofReal (C * ‖v‖)

private theorem Good.mol_lip {h : (ι → ℝ) → ℝ} {R : ℝ} (hh : Good h R) {Ψ : (ι → ℝ) → ℂ} {C : ℝ}
    (hΨc : Continuous Ψ) (hΨi : Integrable Ψ) (hC : 0 ≤ C) (hL : LipOne Ψ C) (i : ℕ)
    (y y' : ι → ℝ) : ‖mol Ψ i h y - mol Ψ i h y'‖ ≤ C * 2 ^ i * ‖y - y'‖ := by
  have hs : (0 : ℝ) < 2 ^ i := by positivity
  have hki : Integrable (ker Ψ i) := by
    refine ⟨(continuous_ker hΨc i).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_ker]
    exact hΨi.2
  have hhb : ∀ z, ‖(h z : ℂ)‖ ≤ 1 := fun z ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (hh.nonneg z)]; exact hh.le_one z
  have hint : ∀ y, Integrable fun z ↦ ker Ψ i (y - z) * (h z : ℂ) := fun y ↦
    (hki.comp_sub_left y).mul_bdd (c := 1)
      (Complex.measurable_ofReal.comp hh.meas).aestronglyMeasurable (ae_of_all _ hhb)
  have hshift : ∫⁻ w, ‖ker Ψ i (w + (y - y')) - ker Ψ i w‖ₑ ≤
      ENNReal.ofReal (C * 2 ^ i * ‖y - y'‖) := by
    have h1 := lintegral_affine (0 : ι → ℝ) hs fun w ↦ ‖Ψ (w + (2 : ℝ) ^ i • (y - y')) - Ψ w‖ₑ
    simp only [zero_add] at h1
    have h2 : ∀ w, ‖ker Ψ i (w + (y - y')) - ker Ψ i w‖ₑ = ENNReal.ofReal ((2 : ℝ) ^ (i * dm ι)) *
        ‖Ψ ((2 : ℝ) ^ i • w + (2 : ℝ) ^ i • (y - y')) - Ψ ((2 : ℝ) ^ i • w)‖ₑ := fun w ↦ by
      rw [ker, ker, ← mul_sub, enorm_mul, ← ofReal_norm (((2 : ℝ) ^ (i * dm ι) : ℝ) : ℂ),
        Complex.norm_real, Real.norm_of_nonneg (by positivity), smul_add]
    simp only [h2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    have h3 : (2 : ℝ) ^ (i * dm ι) * (((2 : ℝ) ^ i) ^ Fintype.card ι)⁻¹ = 1 := by
      rw [Real.rpow_mul two_pos.le, Real.rpow_natCast, Real.rpow_natCast]
      exact mul_inv_cancel₀ (by positivity)
    rw [h3, ENNReal.ofReal_one, one_mul]
    refine (hL _).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [norm_smul, Real.norm_of_nonneg hs.le]; ring
  have h4 : ‖mol Ψ i h y - mol Ψ i h y'‖ₑ ≤ ENNReal.ofReal (C * 2 ^ i * ‖y - y'‖) := by
    rw [mol_eq, mol_eq, ← integral_sub (hint y) (hint y')]
    refine le_trans ?_ hshift
    rw [← lintegral_sub_left_eq_self (fun w ↦ ‖ker Ψ i (w + (y - y')) - ker Ψ i w‖ₑ) y']
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z ↦ ?_)
    have h5 : y' - z + (y - y') = y - z := by abel
    rw [← sub_mul, enorm_mul, h5]
    have h2 : ‖(h z : ℂ)‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hhb z)
    exact (mul_le_mul_right h2 _).trans (mul_one _).le
  rw [← ofReal_norm] at h4
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4

/-- A kernel with an integrable gradient bound. -/
private theorem lipOne_of_deriv {Ψ : (ι → ℝ) → ℂ} (hΨi : Integrable Ψ) (hd : Differentiable ℝ Ψ)
    {C : ℝ} (hC : 0 < C)
    (hb : ∀ w, ‖fderiv ℝ Ψ w‖ ≤ C * (1 + ‖w‖) ^ (-((Fintype.card ι + 1 : ℕ) : ℝ))) :
    ∃ C' : ℝ, 0 ≤ C' ∧ LipOne Ψ C' := by
  set n : ℕ := Fintype.card ι + 1 with hn
  have hJ : Integrable fun w : ι → ℝ ↦ (1 + ‖w‖) ^ (-(n : ℝ)) :=
    integrable_one_add_norm (by
      rw [Module.finrank_fintype_fun_eq_card]; exact_mod_cast Nat.lt_succ_self _)
  set J : ℝ := ∫ w : ι → ℝ, (1 + ‖w‖) ^ (-(n : ℝ)) with hJd
  have hJ0 : 0 ≤ J := integral_nonneg fun w ↦ by positivity
  set J' : ℝ := ∫ w, ‖Ψ w‖ with hJ'
  have hJ'0 : 0 ≤ J' := integral_nonneg fun w ↦ norm_nonneg _
  refine ⟨C * 2 ^ n * J + 2 * J', by positivity, fun v ↦ ?_⟩
  rcases le_total ‖v‖ 1 with hv | hv
  · have hpt : ∀ w, ‖Ψ (w + v) - Ψ w‖ ≤ C * 2 ^ n * ‖v‖ * (1 + ‖w‖) ^ (-(n : ℝ)) := by
      intro w
      have h1 : ∀ x ∈ segment ℝ w (w + v), ‖fderiv ℝ Ψ x‖ ≤ C * 2 ^ n * (1 + ‖w‖) ^ (-(n : ℝ)) := by
        intro x hx
        have h2 : ‖w‖ ≤ ‖x‖ + 1 := by
          obtain ⟨t, ht, rfl⟩ := (segment_eq_image' ℝ w (w + v)).subset hx
          simp only [add_sub_cancel_left]
          have h3 : ‖t • v‖ ≤ 1 := by
            rw [norm_smul, Real.norm_of_nonneg ht.1]
            exact mul_le_one₀ ht.2 (norm_nonneg _) hv
          have h4 := norm_sub_le (w + t • v) (t • v)
          rw [add_sub_cancel_right] at h4
          linarith
        have h5 : (1 + ‖w‖) / 2 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
        refine (hb x).trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hC.le
        calc (1 + ‖x‖) ^ (-(n : ℝ)) ≤ ((1 + ‖w‖) / 2) ^ (-(n : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) h5 (by simp)
          _ = _ := by
              rw [Real.div_rpow (by positivity) two_pos.le, Real.rpow_neg two_pos.le,
                Real.rpow_natCast, div_inv_eq_mul, mul_comm]
      have h6 := (convex_segment w (w + v)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun x _ ↦ hd x) h1 (left_mem_segment ℝ w (w + v)) (right_mem_segment ℝ w (w + v))
      rw [add_sub_cancel_left] at h6
      exact h6.trans (le_of_eq (by ring))
    calc ∫⁻ w, ‖Ψ (w + v) - Ψ w‖ₑ
        ≤ ∫⁻ w, ENNReal.ofReal (C * 2 ^ n * ‖v‖ * (1 + ‖w‖) ^ (-(n : ℝ))) :=
          lintegral_mono fun w ↦ by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hpt w)
      _ = ENNReal.ofReal (C * 2 ^ n * ‖v‖ * J) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hJ.const_mul _)
            (ae_of_all _ fun w ↦ by positivity), integral_const_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hJ'0 (norm_nonneg v)])
  · have h1 : ∫⁻ w, ‖Ψ w‖ₑ = ENNReal.ofReal J' := by
      rw [hJ', integral_norm_eq_lintegral_enorm hΨi.aestronglyMeasurable,
        ENNReal.ofReal_toReal hΨi.2.ne]
    calc ∫⁻ w, ‖Ψ (w + v) - Ψ w‖ₑ ≤ ∫⁻ w, (‖Ψ (w + v)‖ₑ + ‖Ψ w‖ₑ) :=
          lintegral_mono fun w ↦ enorm_sub_le
      _ = ENNReal.ofReal J' + ENNReal.ofReal J' := by
          have hm : Measurable fun w ↦ ‖Ψ (w + v)‖ₑ :=
            (hd.continuous.comp (continuous_id.add continuous_const)).measurable.enorm
          rw [lintegral_add_left hm, lintegral_add_right_eq_self (fun w ↦ ‖Ψ w‖ₑ) v, h1]
      _ = ENNReal.ofReal (2 * J') := by rw [← ENNReal.ofReal_add hJ'0 hJ'0, two_mul]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : 0 ≤ C * 2 ^ n * J := by positivity
          nlinarith [mul_nonneg h2 (norm_nonneg v)]

private theorem integrable_ker {Ψ : (ι → ℝ) → ℂ} (hΨc : Continuous Ψ) (hΨi : Integrable Ψ) (i : ℕ) :
    Integrable (ker Ψ i) := by
  refine ⟨(continuous_ker hΨc i).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_ker]
  exact hΨi.2

/-- The transform of the rescaled kernel. -/
private theorem ker_transform {χ Ψ : (ι → ℝ) → ℂ}
    (hχ : ∀ x, χ x = ∫ w, Ψ w *
      Complex.exp (((-(2 * Real.pi * ∑ j, w j * x j) : ℝ) : ℂ) * Complex.I)) (i : ℕ) (ξ : ι → ℝ) :
    ∫ w, ker Ψ i w * Complex.exp (((-(2 * Real.pi * ∑ j, w j * ξ j) : ℝ) : ℂ) * Complex.I) =
      χ ((2 : ℝ)⁻¹ ^ i • ξ) := by
  have hst : (2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ i = 1 := by rw [← mul_pow]; norm_num
  have h1 := Measure.integral_comp_smul (volume : Measure (ι → ℝ))
    (fun w ↦ Ψ w * Complex.exp (((-(2 * Real.pi * ∑ j, w j * ((2 : ℝ)⁻¹ ^ i • ξ) j) : ℝ) : ℂ) *
      Complex.I)) ((2 : ℝ) ^ i)
  rw [Module.finrank_fintype_fun_eq_card, abs_of_pos (by positivity), ← hχ] at h1
  have h2 : ∀ w : ι → ℝ, ∑ j, ((2 : ℝ) ^ i • w) j * ((2 : ℝ)⁻¹ ^ i • ξ) j = ∑ j, w j * ξ j :=
    fun w ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      calc _ = ((2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ i) * (w j * ξ j) := by ring
        _ = _ := by rw [hst, one_mul]
  simp only [h2] at h1
  have h4 : ∀ w : ι → ℝ, ker Ψ i w *
      Complex.exp (((-(2 * Real.pi * ∑ j, w j * ξ j) : ℝ) : ℂ) * Complex.I) =
      (((2 : ℝ) ^ (i * dm ι) : ℝ) : ℂ) * (Ψ ((2 : ℝ) ^ i • w) *
        Complex.exp (((-(2 * Real.pi * ∑ j, w j * ξ j) : ℝ) : ℂ) * Complex.I)) := fun w ↦ by
    rw [ker, mul_assoc]
  simp only [h4]
  rw [integral_const_mul, h1, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  have h3 : (2 : ℝ) ^ (i * dm ι) * (((2 : ℝ) ^ i) ^ Fintype.card ι)⁻¹ = 1 := by
    rw [Real.rpow_mul two_pos.le, Real.rpow_natCast, Real.rpow_natCast]
    exact mul_inv_cancel₀ (by positivity)
  rw [h3, Complex.ofReal_one, one_mul]

private theorem Good.joint {h : (ι → ℝ) → ℝ} {R : ℝ} (hh : Good h R) {Ψ : (ι → ℝ) → ℂ}
    (hΨc : Continuous Ψ) (hΨi : Integrable Ψ) (i : ℕ) :
    Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦ ker Ψ i (p.1 - p.2) * (h p.2 : ℂ))
      (volume.prod volume) := by
  have h1 := hh.integrable.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ)
    (integrable_ker hΨc hΨi i)
  refine h1.congr (ae_of_all _ fun p ↦ ?_)
  simp only [ContinuousLinearMap.mul_apply']
  exact mul_comm _ _

private theorem Good.mol_integrable {h : (ι → ℝ) → ℝ} {R : ℝ} (hh : Good h R) {Ψ : (ι → ℝ) → ℂ}
    (hΨc : Continuous Ψ) (hΨi : Integrable Ψ) (i : ℕ) : Integrable (mol Ψ i h) := by
  have h1 := (hh.joint hΨc hΨi i).integral_prod_left
  exact h1.congr (ae_of_all _ fun y ↦ (mol_eq Ψ i h y).symm)

/-- The transform of the mollification. -/
private theorem Good.mol_transform {h : (ι → ℝ) → ℝ} {R : ℝ} (hh : Good h R) {χ Ψ : (ι → ℝ) → ℂ}
    (hΨc : Continuous Ψ) (hΨi : Integrable Ψ)
    (hχ : ∀ x, χ x = ∫ w, Ψ w *
      Complex.exp (((-(2 * Real.pi * ∑ j, w j * x j) : ℝ) : ℂ) * Complex.I)) (i : ℕ) (ξ : ι → ℝ) :
    ∫ y, mol Ψ i h y * Complex.exp (((-(2 * Real.pi * ∑ j, y j * ξ j) : ℝ) : ℂ) * Complex.I) =
      χ ((2 : ℝ)⁻¹ ^ i • ξ) * hat h ξ := by
  let e : (ι → ℝ) → ℂ := fun y ↦
    Complex.exp (((-(2 * Real.pi * ∑ j, y j * ξ j) : ℝ) : ℂ) * Complex.I)
  have hec : Continuous e := by simp only [e]; fun_prop
  have hen : ∀ y, ‖e y‖ ≤ 1 := fun y ↦ (Complex.norm_exp_ofReal_mul_I _).le
  have hadd : ∀ y z, e (y + z) = e y * e z := fun y z ↦ by
    simp only [e]
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    congr 3
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  let F : (ι → ℝ) → (ι → ℝ) → ℂ := fun y z ↦ ker Ψ i (y - z) * (h z : ℂ) * e y
  have hF : Integrable (Function.uncurry F) (volume.prod volume) :=
    (hh.joint hΨc hΨi i).mul_bdd (c := 1) (hec.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun p ↦ hen p.1)
  have e1 : ∀ y, mol Ψ i h y * e y = ∫ z, F y z := fun y ↦ by
    rw [mol_eq, ← integral_mul_const]
  change ∫ y, mol Ψ i h y * e y = _
  simp only [e1]
  rw [integral_integral_swap hF, hh.hat_eq ξ, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only
  have e2 : ∫ y, F y z = ∫ w, ker Ψ i w * (h z : ℂ) * e (w + z) := by
    rw [← integral_sub_right_eq_self (fun w ↦ ker Ψ i w * (h z : ℂ) * e (w + z)) z]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [F, sub_add_cancel]
  rw [e2, ← ker_transform hχ i ξ, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp only [hadd]
  simp only [e]
  ring

/-- A bounded multiplier that vanishes on low frequencies. -/
private theorem high_freq (h : (ι → ℝ) → ℝ) {β B : ℝ} (hβ : 0 < β) (hB : 0 ≤ B) (i : ℕ)
    (m : (ι → ℝ) → ℂ) (hm : ∀ ξ, ‖m ξ‖ ≤ B) (hm0 : ∀ ξ, ‖ξ‖ ≤ 2 ^ i → m ξ = 0) :
    ∫⁻ ξ, ‖m ξ * hat h ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (B ^ 2 * 2 ^ (-(β * i))) *
      ∫⁻ ξ, ‖hat h ξ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ξ‖) ^ β) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ ↦ ?_
  rcases le_total ‖ξ‖ (2 ^ i) with hx | hx
  · rw [hm0 ξ hx]; simp
  · have h1 : ‖m ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (B ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hm ξ) 2)
    have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 ^ (-(β * i))) * ENNReal.ofReal ((1 + ‖ξ‖) ^ β) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : (2 : ℝ) ^ (β * i) ≤ (1 + ‖ξ‖) ^ β := by
        rw [mul_comm, Real.rpow_mul two_pos.le, Real.rpow_natCast]
        exact Real.rpow_le_rpow (by positivity) (by linarith) hβ.le
      rw [Real.rpow_neg two_pos.le, ← div_eq_inv_mul]
      exact (one_le_div (by positivity)).2 h3
    rw [enorm_mul, mul_pow]
    calc ‖m ξ‖ₑ ^ 2 * ‖hat h ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (B ^ 2) * ‖hat h ξ‖ₑ ^ 2 * 1 := by
          rw [mul_one]; gcongr
      _ ≤ ENNReal.ofReal (B ^ 2) * ‖hat h ξ‖ₑ ^ 2 *
          (ENNReal.ofReal (2 ^ (-(β * i))) * ENNReal.ofReal ((1 + ‖ξ‖) ^ β)) := by gcongr
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ring

private theorem Good.cut_props {h : (ι → ℝ) → ℝ} {R : ℝ} (hh : Good h R) {χ : (ι → ℝ) → ℂ}
    (hχc : Continuous χ) (hχs : HasCompactSupport χ) (i : ℕ) :
    Integrable (fun ξ ↦ χ ((2 : ℝ)⁻¹ ^ i • ξ) * hat h ξ) ∧
      MemLp (fun ξ ↦ χ ((2 : ℝ)⁻¹ ^ i • ξ) * hat h ξ) 2 volume := by
  have hs : (2 : ℝ)⁻¹ ^ i ≠ 0 := by positivity
  have hc : Continuous fun ξ ↦ χ ((2 : ℝ)⁻¹ ^ i • ξ) * hat h ξ :=
    (hχc.comp (continuous_const_smul _)).mul hh.continuous_hat
  have hcs : HasCompactSupport fun ξ ↦ χ ((2 : ℝ)⁻¹ ^ i • ξ) * hat h ξ :=
    (hχs.comp_smul hs).mul_right
  exact ⟨hc.integrable_of_hasCompactSupport hcs, hc.memLp_of_hasCompactSupport hcs⟩

/-- The mollification is close to the function in `L²`. -/
private theorem Good.mol_close {h : (ι → ℝ) → ℝ} {R : ℝ} (hh : Good h R) {χ Ψ : (ι → ℝ) → ℂ}
    (hχc : Continuous χ) (hχs : HasCompactSupport χ) (hχ1 : ∀ x ∈ closedBall (0 : ι → ℝ) 1, χ x = 1)
    {B : ℝ} (hB : ∀ x, ‖χ x‖ ≤ B) (hΨc : Continuous Ψ) (hΨi : Integrable Ψ)
    (hΨ : ∀ y, Ψ y = ∫ ξ, χ ξ * Complex.exp (((2 * Real.pi * ∑ j, y j * ξ j : ℝ) : ℂ) * Complex.I))
    (hχ : ∀ x, χ x = ∫ w, Ψ w *
      Complex.exp (((-(2 * Real.pi * ∑ j, w j * x j) : ℝ) : ℂ) * Complex.I))
    {β : ℝ} (hβ : 0 < β) (i : ℕ) :
    ∫⁻ y, ‖mol Ψ i h y - (h y : ℂ)‖ₑ ^ 2 ≤ ENNReal.ofReal ((B + 1) ^ 2 * 2 ^ (-(β * i))) *
      ∫⁻ ξ, ‖hat h ξ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ξ‖) ^ β) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hχi : Integrable χ := hχc.integrable_of_hasCompactSupport hχs
  obtain ⟨hu1, hu2⟩ := hh.cut_props hχc hχs i
  have hmi := hh.mol_integrable hΨc hΨi i
  have hm2 : MemLp (mol Ψ i h) 2 volume := by
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 fun h4 ↦ ?_)
    have h3 := eLpNorm_two_sq volume (mol Ψ i h) hmi.aestronglyMeasurable
    have h5 := plancherel_fi _ hu1 hu2
    simp only [← hh.mol_fourier hχc hχi hΨ i] at h5
    rw [h5, ← eLpNorm_two_sq _ _ hu1.aestronglyMeasurable, h4] at h3
    have h6 : eLpNorm (fun ξ ↦ χ ((2 : ℝ)⁻¹ ^ i • ξ) * hat h ξ) 2 volume ≠ ∞ :=
      ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).1 hu2).ne
    exact (ENNReal.pow_ne_top (n := 2) h6) (by rw [← h3]; simp)
  have hd1 : Integrable fun y ↦ mol Ψ i h y - (h y : ℂ) := hmi.sub hh.integrable
  have hd2 : MemLp (fun y ↦ mol Ψ i h y - (h y : ℂ)) 2 volume := hm2.sub hh.memLp
  rw [← plancherel_ff _ hd1 hd2]
  refine le_trans (le_of_eq (lintegral_congr fun ξ ↦ ?_)) (high_freq h hβ (by positivity) i
    (fun ξ ↦ χ ((2 : ℝ)⁻¹ ^ i • ξ) - 1) (fun ξ ↦ ?_) fun ξ hξ ↦ ?_)
  · have hec : Continuous fun y : ι → ℝ ↦
        Complex.exp (((-(2 * Real.pi * ∑ j, y j * ξ j) : ℝ) : ℂ) * Complex.I) := by fun_prop
    have hb : ∀ {f : (ι → ℝ) → ℂ}, Integrable f → Integrable fun y ↦ f y *
        Complex.exp (((-(2 * Real.pi * ∑ j, y j * ξ j) : ℝ) : ℂ) * Complex.I) := fun hf ↦
      hf.mul_bdd (c := 1) hec.aestronglyMeasurable
        (ae_of_all _ fun p ↦ (Complex.norm_exp_ofReal_mul_I _).le)
    congr 2
    simp only [sub_mul]
    rw [integral_sub (hb hmi) (hb hh.integrable), hh.mol_transform hΨc hΨi hχ, ← hh.hat_eq, one_mul]
  · exact (norm_sub_le _ _).trans (by rw [norm_one]; gcongr; exact hB _)
  · have h1 : (2 : ℝ)⁻¹ ^ i • ξ ∈ closedBall (0 : ι → ℝ) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), inv_pow,
        ← div_eq_inv_mul]
      exact (div_le_one (by positivity)).2 hξ
    simp only [hχ1 _ h1, sub_self]

theorem exists_mollifier (β R : ℝ) (hβ : 0 < β) :
    ∃ Ψ : (ι → ℝ) → ℂ, Continuous Ψ ∧ Integrable Ψ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ h : (ι → ℝ) → ℝ, Measurable h → (∀ y, 0 ≤ h y) → (∀ y, h y ≤ 1) →
        (∀ y, y ∉ closedBall 0 R → h y = 0) →
        (∀ i, Continuous (mol Ψ i h)) ∧ (∀ i y, ‖mol Ψ i h y‖ ≤ C) ∧
        (∀ i y y', ‖(mol Ψ (i + 1) h y - mol Ψ i h y) - (mol Ψ (i + 1) h y' - mol Ψ i h y')‖ ≤
          C * 2 ^ i * ‖y - y'‖) ∧
        (∀ F : Set (ι → ℝ), IsClosed F → (∀ y, y ∉ F → h y = 0) → ∀ y, y ∉ F →
          Tendsto (fun i ↦ mol Ψ i h y) atTop (𝓝 0)) ∧
        (∀ i, ∫⁻ y, ‖mol Ψ i h y - (h y : ℂ)‖ₑ ^ 2 ≤ ENNReal.ofReal (C * 2 ^ (-(β * i))) *
          ∫⁻ ξ, ‖ft (volume.withDensity fun y ↦ ENNReal.ofReal (h y)) ξ‖ₑ ^ 2 *
            ENNReal.ofReal ((1 + ‖ξ‖) ^ β)) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ i, ∃ u : (ι → ℝ) → ℂ, MemLp u 2 volume ∧ Integrable u ∧
          (∀ y, mol Ψ (i + 1) h y - mol Ψ i h y =
            ∫ ξ, u ξ * Complex.exp (((2 * Real.pi * ∑ j, y j * ξ j : ℝ) : ℂ) * Complex.I)) ∧
          (∀ ξ, ‖ξ‖ < c * 2 ^ i → u ξ = 0) ∧
          ∫⁻ ξ, ‖u ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (C * 2 ^ (-(β * i))) *
            ∫⁻ ξ, ‖ft (volume.withDensity fun y ↦ ENNReal.ofReal (h y)) ξ‖ₑ ^ 2 *
              ENNReal.ofReal ((1 + ‖ξ‖) ^ β) := by
  obtain ⟨χ, hs, hcs, hχ1⟩ := exists_cutoff (ι := ι) 1
  obtain ⟨Φ, hΦc, hΦd, hΦ1, hΦ2⟩ := bump_fourier χ hs hcs
  have hχc : Continuous χ := hs.continuous
  have hχi : Integrable χ := hχc.integrable_of_hasCompactSupport hcs
  obtain ⟨B, hB⟩ := hcs.exists_bound_of_continuous hχc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨C₁, -, hdec⟩ := hΦd (Fintype.card ι + 1)
  have hΦi : Integrable Φ := integrable_of_decay hΦc (by omega) hdec
  let Ψ : (ι → ℝ) → ℂ := fun y ↦ Φ (-y)
  have hΨc : Continuous Ψ := hΦc.comp continuous_neg
  have hΨi : Integrable Ψ := hΦi.comp_neg
  have hΨ : ∀ y, Ψ y = ∫ ξ, χ ξ *
      Complex.exp (((2 * Real.pi * ∑ j, y j * ξ j : ℝ) : ℂ) * Complex.I) := fun y ↦ by
    simp only [Ψ]
    rw [hΦ1]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    have e1 : -(2 * Real.pi * ∑ j, ξ j * (-y) j) = 2 * Real.pi * ∑ j, y j * ξ j := by
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_neg]
      simp only [mul_comm]
    simp only [e1]
  have hχ : ∀ x, χ x = ∫ w, Ψ w *
      Complex.exp (((-(2 * Real.pi * ∑ j, w j * x j) : ℝ) : ℂ) * Complex.I) := fun x ↦ by
    rw [hΦ2 x, ← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    have e1 : 2 * Real.pi * ∑ j, x j * (-w) j = -(2 * Real.pi * ∑ j, w j * x j) := by
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      simp only [mul_comm]
    simp only [Ψ, e1]
  obtain ⟨hΦdiff, C₂, hC₂, hΦf⟩ := bump_fourier_deriv χ hs hcs Φ hΦ1 (Fintype.card ι + 1)
  have hΨdiff : Differentiable ℝ Ψ := hΦdiff.comp differentiable_id.neg
  have hΨf : ∀ w, ‖fderiv ℝ Ψ w‖ ≤ C₂ * (1 + ‖w‖) ^ (-((Fintype.card ι + 1 : ℕ) : ℝ)) := fun w ↦ by
    have h0 : HasFDerivAt (fun x : ι → ℝ ↦ -x) (-(ContinuousLinearMap.id ℝ (ι → ℝ))) w :=
      (hasFDerivAt_id w).neg
    have h1 : fderiv ℝ Ψ w = (fderiv ℝ Φ (-w)).comp (-(ContinuousLinearMap.id ℝ (ι → ℝ))) :=
      ((hΦdiff (-w)).hasFDerivAt.comp w h0).fderiv
    have h2 := hΦf (-w)
    rw [norm_neg] at h2
    rw [h1]
    calc _ ≤ ‖fderiv ℝ Φ (-w)‖ * ‖-(ContinuousLinearMap.id ℝ (ι → ℝ))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ Φ (-w)‖ * 1 := by
          gcongr; rw [norm_neg]; exact ContinuousLinearMap.norm_id_le
      _ ≤ _ := by rw [mul_one]; exact h2
  obtain ⟨C₃, hC₃, hlip⟩ := lipOne_of_deriv hΨi hΨdiff hC₂ hΨf
  set J : ℝ := ∫ w, ‖Ψ w‖ with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun w ↦ norm_nonneg _
  set C : ℝ := J + 3 * C₃ + (B + 1) ^ 2 + (2 * B) ^ 2 + 1 with hC
  have hp1 : 0 ≤ (B + 1) ^ 2 := sq_nonneg _
  have hp2 : 0 ≤ (2 * B) ^ 2 := sq_nonneg _
  have hC0 : 0 < C := by linarith
  refine ⟨Ψ, hΨc, hΨi, C, hC0, fun h hm h0 h1 hR ↦ ?_⟩
  have hh : Good h R := ⟨hm, h0, h1, hR⟩
  have hL := fun i ↦ hh.mol_lip hΨc hΨi hC₃ hlip i
  refine ⟨fun i ↦ ?_, fun i y ↦ (hh.mol_bdd hΨi i y).trans (by linarith), fun i y y' ↦ ?_,
    fun F hF hhF y hy ↦ hh.mol_off hΨc hΨi hF hhF hy, fun i ↦ ?_, 1, one_pos, fun i ↦ ?_⟩
  · have h2 : LipschitzWith (Real.toNNReal (C₃ * 2 ^ i)) (mol Ψ i h) :=
      LipschitzWith.of_dist_le_mul fun y y' ↦ by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
        exact hL i y y'
    exact h2.continuous
  · calc _ = ‖(mol Ψ (i + 1) h y - mol Ψ (i + 1) h y') - (mol Ψ i h y - mol Ψ i h y')‖ := by
          congr 1; ring
      _ ≤ C₃ * 2 ^ (i + 1) * ‖y - y'‖ + C₃ * 2 ^ i * ‖y - y'‖ :=
          (norm_sub_le _ _).trans (add_le_add (hL _ _ _) (hL _ _ _))
      _ = 3 * C₃ * 2 ^ i * ‖y - y'‖ := by ring
      _ ≤ C * 2 ^ i * ‖y - y'‖ := by gcongr; linarith
  · refine (hh.mol_close hχc hcs hχ1 hB hΨc hΨi hΨ hχ hβ i).trans ?_
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    gcongr; linarith
  · obtain ⟨hu1, hu2⟩ := hh.cut_props hχc hcs i
    obtain ⟨hv1, hv2⟩ := hh.cut_props hχc hcs (i + 1)
    have hlow : ∀ (l : ℕ) (ξ : ι → ℝ), ‖ξ‖ ≤ 2 ^ l → χ ((2 : ℝ)⁻¹ ^ l • ξ) = 1 := fun l ξ hξ ↦ by
      refine hχ1 _ ?_
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), inv_pow,
        ← div_eq_inv_mul]
      exact (div_le_one (by positivity)).2 hξ
    have hzero : ∀ ξ : ι → ℝ, ‖ξ‖ ≤ 2 ^ i →
        χ ((2 : ℝ)⁻¹ ^ (i + 1) • ξ) - χ ((2 : ℝ)⁻¹ ^ i • ξ) = 0 := fun ξ hξ ↦ by
      rw [hlow i ξ hξ, hlow (i + 1) ξ (hξ.trans (pow_le_pow_right₀ one_le_two (Nat.le_succ i))),
        sub_self]
    refine ⟨fun ξ ↦ χ ((2 : ℝ)⁻¹ ^ (i + 1) • ξ) * hat h ξ - χ ((2 : ℝ)⁻¹ ^ i • ξ) * hat h ξ,
      hv2.sub hu2, hv1.sub hu1, fun y ↦ ?_, fun ξ hξ ↦ ?_, ?_⟩
    · have hec : Continuous fun ξ : ι → ℝ ↦
          Complex.exp (((2 * Real.pi * ∑ j, y j * ξ j : ℝ) : ℂ) * Complex.I) := by fun_prop
      have hb : ∀ {f : (ι → ℝ) → ℂ}, Integrable f → Integrable fun ξ ↦ f ξ *
          Complex.exp (((2 * Real.pi * ∑ j, y j * ξ j : ℝ) : ℂ) * Complex.I) := fun hf ↦
        hf.mul_bdd (c := 1) hec.aestronglyMeasurable
          (ae_of_all _ fun p ↦ (Complex.norm_exp_ofReal_mul_I _).le)
      rw [hh.mol_fourier hχc hχi hΨ, hh.mol_fourier hχc hχi hΨ, ← integral_sub (hb hv1) (hb hu1)]
      exact integral_congr_ae (ae_of_all _ fun ξ ↦ (sub_mul _ _ _).symm)
    · rw [one_mul] at hξ
      change χ ((2 : ℝ)⁻¹ ^ (i + 1) • ξ) * hat h ξ - χ ((2 : ℝ)⁻¹ ^ i • ξ) * hat h ξ = 0
      rw [← sub_mul, hzero ξ hξ.le, zero_mul]
    · simp only [← sub_mul]
      refine (high_freq h hβ (B := 2 * B) (by positivity) i _ (fun ξ ↦ ?_) hzero).trans ?_
      · have e1 := hB ((2 : ℝ)⁻¹ ^ (i + 1) • ξ)
        have e2 := hB ((2 : ℝ)⁻¹ ^ i • ξ)
        exact (norm_sub_le _ _).trans (by linarith)
      · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        gcongr; linarith

end NullSec
