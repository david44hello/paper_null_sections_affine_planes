-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Slice
public import NullSections.Flag
public import NullSections.TransGauss
public import NullSections.TransBins

/-!
# Translating projected points

If boxes have small mass, a measure cannot be carried by points with null sections.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

private abbrev MatA (I L M : Type*) := M → I ⊕ L → ℝ
private abbrev MatD (I L M : Type*) := I ⊕ M → L → ℝ
private abbrev MatX (I M : Type*) := M → I → ℝ
private abbrev MatQ (I L : Type*) := I → L → ℝ
private abbrev Pt (I L M : Type*) := (I ⊕ L) ⊕ M → ℝ
private abbrev Freq (I M : Type*) := I ⊕ M → ℝ

private theorem choose_exponents (j θ ε : ℝ) (hj : θ < j) (hε : 0 < ε) :
    ∃ lam κ₀ : ℝ, 0 < lam ∧ j - θ - ε < lam ∧ 0 < κ₀ ∧ κ₀ ≤ 1 ∧
      lam + 2 * κ₀ < j - θ := by
  let d := min ε (j - θ) / 2
  have hd : 0 < d := by
    dsimp [d]
    exact div_pos (lt_min hε (sub_pos.mpr hj)) (by norm_num)
  have hd₁ : d < ε := by
    dsimp [d]
    linarith [min_le_left ε (j - θ)]
  have hd₂ : d < j - θ := by
    dsimp [d]
    linarith [min_le_right ε (j - θ)]
  refine ⟨j - θ - d, min (d / 4) 1, by linarith, by linarith,
    lt_min (by linarith) (by norm_num), min_le_right _ _, ?_⟩
  linarith [min_le_left (d / 4) 1]

private theorem continuous_comp₂ :
    Continuous fun p : MatX I M × Freq I M ↦ comp p.1 p.2 := by
  unfold comp
  fun_prop

private theorem continuous_up₂ :
    Continuous fun p : MatX I M × (I → ℝ) ↦ up p.1 p.2 := by
  apply continuous_pi
  intro i
  cases i with
  | inl i =>
    simp only [up, Sum.elim_inl]
    fun_prop
  | inr a =>
    simp only [up, Sum.elim_inr]
    fun_prop

private theorem continuous_nsq' : Continuous (nsq : (ι → ℝ) → ℝ) := by
  unfold nsq
  fun_prop

private noncomputable def wave (ξ x : ι → ℝ) : ℂ :=
  Complex.exp (((-(2 * Real.pi * ∑ i, x i * ξ i) : ℝ) : ℂ) * Complex.I)

private theorem continuous_wave :
    Continuous fun p : (ι → ℝ) × (ι → ℝ) ↦ wave p.1 p.2 := by
  unfold wave
  fun_prop

private theorem norm_wave (ξ x : ι → ℝ) : ‖wave ξ x‖ = 1 := by
  simp [wave, Complex.norm_exp]

private theorem wave_swap (ξ x : ι → ℝ) : wave ξ x = wave x ξ := by
  unfold wave
  congr 5
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private theorem wave_add (ξ x y : ι → ℝ) :
    wave ξ (x + y) = wave ξ x * wave ξ y := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  push_cast
  ring

private theorem wave_up (X : MatX I M) (ξ : Freq I M) (h : I → ℝ) :
    wave ξ (up X h) = wave (comp X ξ) h := by
  have he : (∑ i, up X h i * ξ i) = ∑ i, h i * comp X ξ i := by
    rw [Fintype.sum_sum_type]
    simp only [up, Sum.elim_inl, Sum.elim_inr, comp, mul_add,
      Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun a _ ↦ by ring
  simp only [wave, he]

private theorem integral_wave_map {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (T : α → ι → ℝ) (hT : Measurable T) (ξ : ι → ℝ) :
    ft (μ.map T) ξ = ∫ x, wave ξ (T x) ∂μ := by
  change (∫ x, wave ξ x ∂μ.map T) = _
  exact integral_map hT.aemeasurable
    ((continuous_wave.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable)

private theorem ft_dirac' (x ξ : ι → ℝ) :
    ft (Measure.dirac x) ξ = wave ξ x := by
  simp [ft, wave]

private noncomputable def gd (t : ℝ) (x : ι → ℝ) : ℝ :=
  (t ^ (-dm ι))⁻¹ * Real.exp (-Real.pi * (t ^ 2 * nsq x))

private noncomputable def gaussM (ι : Type*) [Fintype ι] (a : ℝ) :
    Measure (ι → ℝ) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (gd a⁻¹ x))

private theorem gd_nonneg {t : ℝ} (ht : 0 < t) (x : ι → ℝ) :
    0 ≤ gd t x := by
  unfold gd
  positivity

private theorem continuous_gd (t : ℝ) : Continuous (gd t : (ι → ℝ) → ℝ) := by
  unfold gd
  have := continuous_nsq' (ι := ι)
  fun_prop

private theorem integrable_gd {t : ℝ} (ht : 0 < t) :
    Integrable (gd t : (ι → ℝ) → ℝ) := by
  have h := integrable_gauss (fun _ : ι ↦ t) (fun _ ↦ ht)
  have he : (fun x : ι → ℝ ↦ Real.exp (-Real.pi * ∑ i, (t * x i) ^ 2)) =
      fun x ↦ Real.exp (-Real.pi * (t ^ 2 * nsq x)) := by
    funext x
    simp only [nsq, mul_pow, Finset.mul_sum]
  rw [he] at h
  exact h.const_mul _

private theorem finite_gaussM {a : ℝ} (ha : 0 < a) :
    IsFiniteMeasure (gaussM ι a) := by
  constructor
  rw [gaussM, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := integrable_gd (ι := ι) (inv_pos.mpr ha)
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) h.hasFiniteIntegral
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

private theorem gaussM_ac (a : ℝ) : gaussM ι a ≪ volume := by
  exact withDensity_absolutelyContinuous _ _

private theorem gauss_integral (t : ℝ) (ht : 0 < t) (ξ : ι → ℝ) :
    (∫ x, wave ξ x * (Real.exp (-Real.pi * (t ^ 2 * nsq x)) : ℝ)) =
      ((t ^ (-dm ι) * Real.exp (-Real.pi * (nsq ξ / t ^ 2)) : ℝ) : ℂ) := by
  have h := pairing_eq_fourier (Measure.dirac ξ) (Measure.dirac (0 : ι → ℝ)) t ht
  have hz (x : ι → ℝ) : wave x 0 = 1 := by simp [wave]
  simp only [integral_dirac, sub_zero, ft_dirac', hz, map_one, mul_one] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards with x
  simp only [wave_swap ξ x]

private theorem ft_gaussM {a : ℝ} (ha : 0 < a) (ξ : ι → ℝ) :
    ft (gaussM ι a) ξ = (Real.exp (-Real.pi * (a ^ 2 * nsq ξ)) : ℝ) := by
  let t := a⁻¹
  have ht : 0 < t := inv_pos.mpr ha
  have hm : Measurable fun x : ι → ℝ ↦ ENNReal.ofReal (gd t x) :=
    (continuous_gd t).measurable.ennreal_ofReal
  have hf : ∀ᵐ x : ι → ℝ ∂volume, ENNReal.ofReal (gd t x) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  change (∫ x, wave ξ x ∂volume.withDensity (fun x ↦ ENNReal.ofReal (gd t x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hm hf]
  calc
    _ = ((t ^ (-dm ι))⁻¹ : ℝ) *
          ∫ x, wave ξ x * (Real.exp (-Real.pi * (t ^ 2 * nsq x)) : ℝ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [ENNReal.toReal_ofReal (gd_nonneg ht x), Complex.real_smul]
      unfold gd
      push_cast
      ring
    _ = _ := by
      rw [gauss_integral t ht]
      have hn : t ^ (-dm ι) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
      have he : nsq ξ / t ^ 2 = a ^ 2 * nsq ξ := by
        dsimp [t]
        rw [inv_pow, div_inv_eq_mul, mul_comm]
      rw [he]
      push_cast
      rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hn), one_mul]

private noncomputable def loss (a : ℝ) (η : I → ℝ) : ℝ :=
  1 - Real.exp (-Real.pi * (a ^ 2 * nsq η))

private theorem loss_nonneg (a : ℝ) (η : I → ℝ) : 0 ≤ loss a η := by
  apply sub_nonneg.mpr
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le)
    (mul_nonneg (sq_nonneg _) (nsq_nonneg _))

private theorem loss_le_one (a : ℝ) (η : I → ℝ) : loss a η ≤ 1 := by
  exact sub_le_self _ (Real.exp_pos _).le

private theorem continuous_loss (a : ℝ) : Continuous (loss a : (I → ℝ) → ℝ) := by
  unfold loss
  have := continuous_nsq' (ι := I)
  fun_prop

private theorem comp_norm_bound (b : ℝ) (X : MatX I M) (hX : X ∈ closedBall 0 b)
    (ξ : Freq I M) :
    ‖ξ‖ ≤ ‖comp X ξ‖ + (dm M * b + 1) * ‖fun a : M ↦ ξ (Sum.inr a)‖ := by
  let ζ : M → ℝ := fun a ↦ ξ (Sum.inr a)
  have hX' : ‖X‖ ≤ b := by simpa [mem_closedBall] using hX
  have hb : 0 ≤ b := (norm_nonneg X).trans hX'
  have hsum (i : I) : ‖∑ a, X a i * ζ a‖ ≤ dm M * b * ‖ζ‖ := by
    calc
      _ ≤ ∑ a, ‖X a i * ζ a‖ := norm_sum_le _ _
      _ ≤ ∑ _a : M, b * ‖ζ‖ := by
        apply Finset.sum_le_sum
        intro a _
        rw [norm_mul]
        exact mul_le_mul
          ((norm_le_pi_norm (X a) i).trans ((norm_le_pi_norm X a).trans hX'))
          (norm_le_pi_norm ζ a) (norm_nonneg _) hb
      _ = _ := by simp [dm, mul_assoc]
  change ‖ξ‖ ≤ ‖comp X ξ‖ + (dm M * b + 1) * ‖ζ‖
  apply (pi_norm_le_iff_of_nonneg (by unfold dm; positivity)).mpr
  intro i
  cases i with
  | inl i =>
    have he : ξ (Sum.inl i) = comp X ξ i - ∑ a, X a i * ζ a := by
      simp [comp, ζ]
    rw [he]
    calc
      _ ≤ ‖comp X ξ i‖ + ‖∑ a, X a i * ζ a‖ := norm_sub_le _ _
      _ ≤ ‖comp X ξ‖ + dm M * b * ‖ζ‖ :=
        add_le_add (norm_le_pi_norm _ _) (hsum i)
      _ ≤ _ := by nlinarith [norm_nonneg ζ]
  | inr a =>
    have hm : 0 ≤ dm M * b * ‖ζ‖ := by unfold dm; positivity
    exact (norm_le_pi_norm ζ a).trans (by nlinarith [norm_nonneg (comp X ξ)])

private theorem neg_power_compare {x y c l : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < c) (hl : 0 ≤ l) (hxy : x ≤ c * y) :
    y ^ (-l) ≤ c ^ l * x ^ (-l) := by
  have h := Real.rpow_le_rpow hx.le hxy hl
  rw [Real.mul_rpow hc.le hy.le] at h
  rw [Real.rpow_neg hy.le, Real.rpow_neg hx.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hx l)).mpr
  rw [inv_mul_eq_div]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hy l)).mpr h

private theorem weight_comp_le (b C θ lam : ℝ) (hb : 0 < b) (hC : 0 ≤ C)
    (hθ : 0 ≤ θ) (hj : θ < dm I) (hl : 0 < lam) (hl' : lam < dm I - θ) :
    ∃ W : ℝ, 0 < W ∧ ∀ ρ : Measure (MatX I M), ρ (closedBall 0 b)ᶜ = 0 →
      Growth ρ (dm M * dm I - θ) C → ∀ ξ : Freq I M,
      ∫⁻ X, ENNReal.ofReal ((1 + ‖comp X ξ‖) ^ (-lam)) ∂ρ ≤
        ENNReal.ofReal W * ENNReal.ofReal ((1 + ‖ξ‖) ^ (-lam)) := by
  obtain ⟨U, hU, hu⟩ := weight_low (I := I) (M := M) b C θ lam hb hC hθ hj hl.le hl'
  obtain ⟨V, hV, hv⟩ := mass_le_mat (M := M) (κ := I) b C (dm M * dm I - θ)
  let c := 2 * (dm M * b + 1)
  have hc : 0 < c := by dsimp [c, dm]; positivity
  refine ⟨max (U * c ^ lam) (2 ^ lam * V), lt_of_lt_of_le (by positivity)
    (le_max_left _ _), ?_⟩
  intro ρ hbox hgr ξ
  let ζ : M → ℝ := fun a ↦ ξ (Sum.inr a)
  let η : I → ℝ := fun i ↦ ξ (Sum.inl i)
  have hp : 0 < 1 + ‖ξ‖ := by positivity
  by_cases hz : 1 + ‖ξ‖ ≤ c * (1 + ‖ζ‖)
  · refine (hu ρ hbox hgr ζ η).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ U * (c ^ lam * (1 + ‖ξ‖) ^ (-lam)) :=
        mul_le_mul_of_nonneg_left (neg_power_compare hp (by positivity) hc hl.le hz) hU.le
      _ = U * c ^ lam * (1 + ‖ξ‖) ^ (-lam) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hmem : ∀ᵐ X ∂ρ, X ∈ closedBall 0 b := by
      rw [ae_iff]
      exact hbox
    have haux : ∀ᵐ X ∂ρ, ENNReal.ofReal ((1 + ‖comp X ξ‖) ^ (-lam)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ lam * (1 + ‖ξ‖) ^ (-lam)) := by
      filter_upwards [hmem] with X hX
      apply ENNReal.ofReal_le_ofReal
      apply neg_power_compare hp (by positivity) (by norm_num) hl.le
      have hx := comp_norm_bound b X hX ξ
      change ‖ξ‖ ≤ ‖comp X ξ‖ + (dm M * b + 1) * ‖ζ‖ at hx
      have hm : 0 ≤ dm M * b := by unfold dm; positivity
      dsimp [c] at hz
      linarith
    refine (lintegral_mono_ae haux).trans ?_
    rw [lintegral_const]
    refine (mul_le_mul_right (hv ρ hbox hgr) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = 2 ^ lam * V * (1 + ‖ξ‖) ^ (-lam) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private theorem square_product_le {u v x y : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal x * ENNReal.ofReal y + ENNReal.ofReal x * ENNReal.ofReal y ≤
      ENNReal.ofReal u⁻¹ * ENNReal.ofReal (v * y ^ 2) +
      ENNReal.ofReal (u * x ^ 2) * ENNReal.ofReal v⁻¹ := by
  rw [← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  field_simp
  nlinarith [sq_nonneg (u * x - v * y)]

private theorem lintegral_pair_add {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g h k : α → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) (hk : Measurable k) :
    (∫⁻ x, f x ∂μ) * (∫⁻ x, g x ∂μ) + (∫⁻ x, h x ∂μ) * (∫⁻ x, k x ∂μ) =
      ∫⁻ x, ∫⁻ y, f x * g y + h x * k y ∂μ ∂μ := by
  have he (x : α) :
      (∫⁻ y, f x * g y + h x * k y ∂μ) =
        f x * (∫⁻ y, g y ∂μ) + h x * (∫⁻ y, k y ∂μ) := by
    have hm : Measurable fun y ↦ f x * g y := measurable_const.mul hg
    rw [lintegral_add_left hm, lintegral_const_mul _ hg, lintegral_const_mul _ hk]
  simp_rw [he]
  have hm : Measurable fun x ↦ f x * (∫⁻ y, g y ∂μ) := hf.mul measurable_const
  rw [lintegral_add_left hm, lintegral_mul_const _ hf, lintegral_mul_const _ hh]

private theorem lintegral_sq_weight {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (w f : α → ℝ) (hw : Measurable w) (hf : Measurable f)
    (hw' : ∀ x, 0 < w x) (hf' : ∀ x, 0 ≤ f x) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ^ 2 ≤
      (∫⁻ x, ENNReal.ofReal (w x)⁻¹ ∂μ) *
        ∫⁻ x, ENNReal.ofReal (w x * f x ^ 2) ∂μ := by
  let F := fun x ↦ ENNReal.ofReal (f x)
  let U := fun x ↦ ENNReal.ofReal (w x)⁻¹
  let V := fun x ↦ ENNReal.ofReal (w x * f x ^ 2)
  have hF : Measurable F := hf.ennreal_ofReal
  have hU : Measurable U := hw.inv.ennreal_ofReal
  have hV : Measurable V := (hw.mul (hf.pow_const 2)).ennreal_ofReal
  let A := (∫⁻ x, F x ∂μ) * ∫⁻ x, F x ∂μ
  let B := (∫⁻ x, U x ∂μ) * ∫⁻ x, V x ∂μ
  have h : A + A ≤ B + B := by
    dsimp only [A, B]
    conv_rhs => arg 2; rw [mul_comm]
    rw [lintegral_pair_add μ F F F F hF hF hF hF,
      lintegral_pair_add μ U V V U hU hV hV hU]
    exact lintegral_mono fun x ↦ lintegral_mono fun y ↦
      square_product_le (hw' x) (hw' y) (hf' x) (hf' y)
  have hab : A ≤ B := by
    by_contra! hh
    exact (not_lt_of_ge h) (ENNReal.add_lt_add hh hh)
  simpa only [A, B, F, U, V, pow_two] using hab

private theorem measurable_glue_fixed (D : MatD I L M) :
    Measurable (fun X : MatX I M ↦ glue X D) :=
  (continuous_glue₂.comp (continuous_id.prodMk continuous_const)).measurable

private noncomputable def onFiber
    (σ : Kernel (MatA I L M) (Pt I L M)) (D : MatD I L M) :
    Kernel (MatX I M) (Pt I L M) :=
  σ.comap (fun X ↦ glue X D) (measurable_glue_fixed D)

private theorem onFiber_apply (σ : Kernel (MatA I L M) (Pt I L M))
    (D : MatD I L M) (X : MatX I M) : onFiber σ D X = σ (glue X D) := by
  rfl

private instance finite_onFiber
    (σ : Kernel (MatA I L M) (Pt I L M)) [IsFiniteKernel σ] (D : MatD I L M) :
    IsFiniteKernel (onFiber σ D) := by
  unfold onFiber
  infer_instance

private theorem measurable_projected {T : Type*} [MeasurableSpace T]
    (σ : Kernel (MatA I L M) (Pt I L M)) [IsFiniteKernel σ]
    {A : T → MatA I L M} {D : T → MatD I L M} {ξ : T → Freq I M}
    (hA : Measurable A) (hD : Measurable D) (hξ : Measurable ξ) :
    Measurable fun p ↦ ft ((σ (A p)).map (TD (D p))) (ξ p) := by
  have he (p : T) : ft ((σ (A p)).map (TD (D p))) (ξ p) =
      ∫ x, wave (ξ p) (TD (D p) x) ∂(σ.comap A hA p) :=
    integral_wave_map _ _ (continuous_TD _).measurable _
  simp_rw [he]
  have hm : Measurable fun p : T × Pt I L M ↦ wave (ξ p.1) (TD (D p.1) p.2) := by
    exact continuous_wave.measurable.comp ((hξ.comp measurable_fst).prodMk
      (continuous_TD₂.measurable.comp ((hD.comp measurable_fst).prodMk measurable_snd)))
  apply StronglyMeasurable.measurable
  exact StronglyMeasurable.integral_kernel_prod_right'
    (κ := σ.comap A hA) hm.stronglyMeasurable

private noncomputable def joint (ρ : Measure (MatX I M))
    (σ : Kernel (MatA I L M) (Pt I L M)) (D : MatD I L M) :=
  ρ.compProd (onFiber σ D)

private instance finite_joint (ρ : Measure (MatX I M)) [IsFiniteMeasure ρ]
    (σ : Kernel (MatA I L M) (Pt I L M)) [IsFiniteKernel σ] (D : MatD I L M) :
    IsFiniteMeasure (joint ρ σ D) := by
  unfold joint
  infer_instance

private noncomputable def nu0 (ρ : Measure (MatX I M))
    (σ : Kernel (MatA I L M) (Pt I L M)) (D : MatD I L M) : Measure (Freq I M) :=
  (joint ρ σ D).map (fun p ↦ TD D p.2)

private noncomputable def nua (ρ : Measure (MatX I M))
    (σ : Kernel (MatA I L M) (Pt I L M)) (D : MatD I L M) (a : ℝ) :
    Measure (Freq I M) :=
  ((joint ρ σ D).prod (gaussM I a)).map
    (fun p ↦ TD D p.1.2 + up p.1.1 p.2)

private instance finite_nu0 (ρ : Measure (MatX I M)) [IsFiniteMeasure ρ]
    (σ : Kernel (MatA I L M) (Pt I L M)) [IsFiniteKernel σ] (D : MatD I L M) :
    IsFiniteMeasure (nu0 ρ σ D) := by
  unfold nu0
  infer_instance

private theorem finite_nua (ρ : Measure (MatX I M)) [IsFiniteMeasure ρ]
    (σ : Kernel (MatA I L M) (Pt I L M)) [IsFiniteKernel σ] (D : MatD I L M)
    {a : ℝ} (ha : 0 < a) : IsFiniteMeasure (nua ρ σ D a) := by
  letI := finite_gaussM (ι := I) ha
  unfold nua
  infer_instance

private theorem continuous_translate (D : MatD I L M) :
    Continuous fun p : (MatX I M × Pt I L M) × (I → ℝ) ↦
      TD D p.1.2 + up p.1.1 p.2 :=
  ((continuous_TD D).comp (continuous_snd.comp continuous_fst)).add
    (continuous_up₂.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))

private theorem lintegral_eq_zero_of_ae_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ≥0∞} (h : ∀ᵐ x ∂μ, f x = 0) :
    (∫⁻ x, f x ∂μ) = 0 := by
  calc
    _ = ∫⁻ _x : α, (0 : ℝ≥0∞) ∂μ := lintegral_congr_ae h
    _ = 0 := by simp

private theorem measurable_project_snd (D : MatD I L M) :
    Measurable fun p : MatX I M × Pt I L M ↦ TD D p.2 :=
  (continuous_TD D).measurable.comp measurable_snd

private theorem nu0_mass (ρ : Measure (MatX I M)) [IsFiniteMeasure ρ]
    (σ : Kernel (MatA I L M) (Pt I L M)) [IsFiniteKernel σ] (D : MatD I L M) :
    nu0 ρ σ D univ = ∫⁻ X, σ (glue X D) univ ∂ρ := by
  rw [nu0, Measure.map_apply (measurable_project_snd D) MeasurableSet.univ,
    preimage_univ, joint, Measure.compProd_apply MeasurableSet.univ]
  simp [onFiber_apply]

private theorem nu0_image (ρ : Measure (MatX I M)) [IsFiniteMeasure ρ]
    (σ : Kernel (MatA I L M) (Pt I L M)) [IsFiniteKernel σ] (D : MatD I L M)
    {K : Set (Pt I L M)} (hK : IsCompact K) (hσK : ∀ A, σ A Kᶜ = 0) :
    nu0 ρ σ D (TD D '' K) = nu0 ρ σ D univ := by
  have hs := (hK.image (continuous_TD D)).measurableSet
  have hz : nu0 ρ σ D (TD D '' K)ᶜ = 0 := by
    rw [nu0, Measure.map_apply (measurable_project_snd D) hs.compl,
      joint, Measure.compProd_apply (hs.compl.preimage (measurable_project_snd D))]
    apply lintegral_eq_zero_of_ae_zero
    filter_upwards with X
    simp only [onFiber_apply]
    apply measure_mono_null _ (hσK _)
    intro x hx hxK
    exact hx ⟨x, hxK, rfl⟩
  have he := measure_add_measure_compl (μ := nu0 ρ σ D) hs
  rwa [hz, add_zero] at he

private theorem nua_image_eq_zero (ρ : Measure (MatX I M)) [IsFiniteMeasure ρ]
    (σ : Kernel (MatA I L M) (Pt I L M)) [IsFiniteKernel σ] (D : MatD I L M)
    {K : Set (Pt I L M)} (hK : IsCompact K)
    (hnull : ∀ᵐ X ∂ρ, ∀ᵐ x ∂σ (glue X D), x ∈ nullPts (dm I) K (glue X D))
    {a : ℝ} (ha : 0 < a) : nua ρ σ D a (TD D '' K) = 0 := by
  letI := finite_gaussM (ι := I) ha
  have hs := (hK.image (continuous_TD D)).measurableSet
  have hm := hs.preimage (continuous_translate D).measurable
  rw [nua, Measure.map_apply (continuous_translate D).measurable hs,
    Measure.prod_apply hm, joint]
  rw [Measure.lintegral_compProd]
  · apply lintegral_eq_zero_of_ae_zero
    filter_upwards [hnull] with X hX
    simp only [onFiber_apply]
    apply lintegral_eq_zero_of_ae_zero
    filter_upwards [hX] with x hx
    exact gaussM_ac (ι := I) a (flag_null (X := X) (D := D) hx)
  · exact measurable_measure_prodMk_left hm

private theorem integrable_wave_comp {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (T : α → ι → ℝ) (hm : Measurable T)
    (ξ : ι → ℝ) : Integrable (fun x ↦ wave ξ (T x)) μ := by
  apply (integrable_const (1 : ℝ)).mono'
  · exact (continuous_wave.measurable.comp
      (measurable_const.prodMk hm)).aestronglyMeasurable
  · exact Eventually.of_forall fun x ↦ (norm_wave _ _).le

private theorem ft_nua (ρ : Measure (MatX I M)) [IsFiniteMeasure ρ]
    (σ : Kernel (MatA I L M) (Pt I L M)) [IsFiniteKernel σ]
    (D : MatD I L M) {a : ℝ} (ha : 0 < a) (ξ : Freq I M) :
    ft (nua ρ σ D a) ξ =
      ∫ p, wave ξ (TD D p.2) *
        (Real.exp (-Real.pi * (a ^ 2 * nsq (comp p.1 ξ))) : ℝ) ∂joint ρ σ D := by
  letI := finite_gaussM (ι := I) ha
  rw [nua, integral_wave_map _ _ (continuous_translate D).measurable,
    integral_prod _ (integrable_wave_comp _ _ (continuous_translate D).measurable ξ)]
  apply integral_congr_ae
  filter_upwards with p
  simp_rw [wave_add, wave_up]
  rw [integral_const_mul]
  change wave ξ (TD D p.2) * ft (gaussM I a) (comp p.1 ξ) = _
  rw [ft_gaussM ha]

private theorem ft_nu0_sub_nua (ρ : Measure (MatX I M)) [IsFiniteMeasure ρ]
    (σ : Kernel (MatA I L M) (Pt I L M)) [IsFiniteKernel σ]
    (D : MatD I L M) {a : ℝ} (ha : 0 < a) (ξ : Freq I M) :
    ft (nu0 ρ σ D) ξ - ft (nua ρ σ D a) ξ =
      ∫ X, ft ((σ (glue X D)).map (TD D)) ξ * (loss a (comp X ξ) : ℂ) ∂ρ := by
  let μ := joint ρ σ D
  let F := fun p : MatX I M × Pt I L M ↦ wave ξ (TD D p.2)
  let r := fun p : MatX I M × Pt I L M ↦
    Real.exp (-Real.pi * (a ^ 2 * nsq (comp p.1 ξ)))
  have hF : Integrable F μ := integrable_wave_comp _ _
    ((continuous_TD D).comp continuous_snd).measurable _
  have hr : Continuous r := by
    have hc : Continuous fun p : MatX I M × Pt I L M ↦ comp p.1 ξ :=
      continuous_comp₂.comp (continuous_fst.prodMk continuous_const)
    have hn := continuous_nsq'.comp hc
    dsimp [r]
    exact (continuous_const.mul (continuous_const.mul hn)).rexp
  have hFr : Integrable (fun p ↦ F p * (r p : ℂ)) μ := by
    apply (integrable_const (1 : ℝ)).mono'
    · exact hF.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp hr).measurable.aestronglyMeasurable
    · filter_upwards with p
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      change ‖wave ξ (TD D p.2)‖ * r p ≤ 1
      rw [norm_wave, one_mul]
      exact sub_nonneg.mp (loss_nonneg a (comp p.1 ξ))
  rw [nu0, integral_wave_map _ _ (measurable_project_snd D), ft_nua ρ σ D ha]
  change (∫ p, F p ∂μ) - (∫ p, F p * (r p : ℂ) ∂μ) = _
  rw [← integral_sub hF hFr]
  have hi : Integrable (fun p ↦ F p - F p * (r p : ℂ)) μ := hF.sub hFr
  unfold μ joint at hi ⊢
  refine (Measure.integral_compProd hi).trans ?_
  apply integral_congr_ae
  filter_upwards with X
  change (∫ x, F (X, x) - F (X, x) * (r (X, x) : ℂ) ∂σ (glue X D)) =
    ft ((σ (glue X D)).map (TD D)) ξ * (loss a (comp X ξ) : ℂ)
  rw [integral_wave_map _ _ (continuous_TD D).measurable, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  dsimp [F, r, loss]
  push_cast
  ring

private noncomputable def cost (σ : Kernel (MatA I L M) (Pt I L M))
    (lam a : ℝ) (A : MatA I L M) (D : MatD I L M) (ξ : Freq I M) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + ‖ξ‖) ^ (-lam) * (1 + ‖comp (fstC A) ξ‖) ^ lam *
    (loss a (comp (fstC A) ξ)) ^ 2) * ‖ft ((σ A).map (TD D)) ξ‖ₑ ^ 2

private theorem measurable_cost {T : Type*} [MeasurableSpace T]
    (σ : Kernel (MatA I L M) (Pt I L M)) [IsFiniteKernel σ] (lam a : ℝ)
    {A : T → MatA I L M} {D : T → MatD I L M} {ξ : T → Freq I M}
    (hA : Measurable A) (hD : Measurable D) (hξ : Measurable ξ) :
    Measurable fun p ↦ cost σ lam a (A p) (D p) (ξ p) := by
  have hc := continuous_comp₂.measurable.comp
    ((continuous_fstC.measurable.comp hA).prodMk hξ)
  have hl := (continuous_loss a).measurable.comp hc
  have hf := measurable_projected σ hA hD hξ
  unfold cost
  exact ((((measurable_const.add hξ.norm).pow_const _).mul
    ((measurable_const.add hc.norm).pow_const _)).mul
      (hl.pow_const 2)).ennreal_ofReal.mul (hf.enorm.pow_const 2)

private theorem ofReal_norm_eq_enorm (z : ℂ) : ENNReal.ofReal ‖z‖ = ‖z‖ₑ := by
  change ENNReal.ofReal (‖z‖₊ : ℝ) = (‖z‖₊ : ℝ≥0∞)
  exact ENNReal.ofReal_coe_nnreal

private theorem cost_glue (σ : Kernel (MatA I L M) (Pt I L M)) (lam a : ℝ)
    (X : MatX I M) (D : MatD I L M) (ξ : Freq I M) :
    cost σ lam a (glue X D) D ξ =
      ENNReal.ofReal ((1 + ‖ξ‖) ^ (-lam)) *
        ENNReal.ofReal ((1 + ‖comp X ξ‖) ^ lam *
          (‖ft ((σ (glue X D)).map (TD D)) ξ‖ * loss a (comp X ξ)) ^ 2) := by
  unfold cost
  rw [fstC_glue, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm_eq_enorm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private theorem fourier_sq_le (ρ : Measure (MatX I M)) [IsFiniteMeasure ρ]
    (σ : Kernel (MatA I L M) (Pt I L M)) [IsFiniteKernel σ]
    (D : MatD I L M) (lam W : ℝ) (hW : 0 ≤ W)
    (hw : ∀ ξ : Freq I M, ∫⁻ X, ENNReal.ofReal ((1 + ‖comp X ξ‖) ^ (-lam)) ∂ρ ≤
      ENNReal.ofReal W * ENNReal.ofReal ((1 + ‖ξ‖) ^ (-lam)))
    {a : ℝ} (ha : 0 < a) (ξ : Freq I M) :
    ‖ft (nu0 ρ σ D) ξ - ft (nua ρ σ D a) ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal W * ∫⁻ X, cost σ lam a (glue X D) D ξ ∂ρ := by
  let w := fun X : MatX I M ↦ (1 + ‖comp X ξ‖) ^ lam
  let F := fun X : MatX I M ↦ ft ((σ (glue X D)).map (TD D)) ξ
  let f := fun X : MatX I M ↦ ‖F X‖ * loss a (comp X ξ)
  have hc : Continuous fun X : MatX I M ↦ comp X ξ :=
    continuous_comp₂.comp (continuous_id.prodMk continuous_const)
  have hm : Measurable w := (measurable_const.add hc.measurable.norm).pow_const _
  have hF : Measurable F :=
    measurable_projected σ (measurable_glue_fixed D) measurable_const measurable_const
  have hf : Measurable f := hF.norm.mul ((continuous_loss a).comp hc).measurable
  have hw' (X : MatX I M) : 0 < w X := by dsimp [w]; positivity
  have hf' (X : MatX I M) : 0 ≤ f X := mul_nonneg (norm_nonneg _) (loss_nonneg _ _)
  have hw₁ : ∫⁻ X, ENNReal.ofReal (w X)⁻¹ ∂ρ ≤
      ENNReal.ofReal W * ENNReal.ofReal ((1 + ‖ξ‖) ^ (-lam)) := by
    have he (X : MatX I M) :
        (w X)⁻¹ = (1 + ‖comp X ξ‖) ^ (-lam) := by
      rw [Real.rpow_neg (by positivity)]
    simp_rw [he]
    exact hw ξ
  rw [ft_nu0_sub_nua ρ σ D ha]
  have hnorm (X : MatX I M) :
      ‖F X * (loss a (comp X ξ) : ℂ)‖ₑ = ENNReal.ofReal (f X) := by
    rw [← ofReal_norm_eq_enorm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (loss_nonneg _ _)]
  change ‖∫ X, F X * (loss a (comp X ξ) : ℂ) ∂ρ‖ₑ ^ 2 ≤ _
  refine (pow_le_pow_left₀ (by positivity) (enorm_integral_le_lintegral_enorm _) 2).trans ?_
  simp_rw [hnorm]
  refine (lintegral_sq_weight ρ w f hm hf hw' hf').trans ?_
  refine (mul_le_mul_left hw₁ _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_right
  simp_rw [cost_glue]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private theorem energy_fiber_le (ρ : Measure (MatX I M)) [IsFiniteMeasure ρ]
    (σ : Kernel (MatA I L M) (Pt I L M)) [IsFiniteKernel σ]
    (D : MatD I L M) (lam W : ℝ) (hW : 0 ≤ W)
    (hw : ∀ ξ : Freq I M, ∫⁻ X, ENNReal.ofReal ((1 + ‖comp X ξ‖) ^ (-lam)) ∂ρ ≤
      ENNReal.ofReal W * ENNReal.ofReal ((1 + ‖ξ‖) ^ (-lam)))
    {a : ℝ} (ha : 0 < a) :
    ∫⁻ ξ, ‖ft (nu0 ρ σ D) ξ - ft (nua ρ σ D a) ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal W * ∫⁻ X, (∫⁻ ξ, cost σ lam a (glue X D) D ξ) ∂ρ := by
  refine (lintegral_mono (fourier_sq_le ρ σ D lam W hW hw ha)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply le_of_eq
  congr 1
  apply lintegral_lintegral_swap
  have hm : Measurable fun p : Freq I M × MatX I M ↦
      cost σ lam a (glue p.2 D) D p.1 :=
    measurable_cost σ lam a ((measurable_glue_fixed D).comp measurable_snd)
      measurable_const measurable_fst
  exact hm.aemeasurable

private theorem compact_dual (ν μ : Measure (ι → ℝ)) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {S : Set (ι → ℝ)} (hS : IsCompact S) (hν : ν S = ν univ) (hμ : μ S = 0) :
    ν univ ^ 2 ≤ (∫⁻ ξ, ‖ft ν ξ - ft μ ξ‖ₑ ^ 2) * (volume S + 1) := by
  let E := ∫⁻ ξ, ‖ft ν ξ - ft μ ξ‖ₑ ^ 2
  by_cases hE : E = ∞
  · change _ ≤ E * _
    rw [hE, ENNReal.top_mul (by positivity)]
    exact le_top
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : ι → ℝ)
  let h := S.indicator (fun _ ↦ (1 : ℝ))
  have hm : Measurable h := measurable_const.indicator hS.measurableSet
  have hb (x : ι → ℝ) : |h x| ≤ 1 := by
    by_cases hx : x ∈ S <;> simp [h, hx]
  have hr (x : ι → ℝ) (hx : x ∉ closedBall 0 R) : h x = 0 :=
    indicator_of_notMem (fun hs ↦ hx (hR hs)) _
  have hi (ρ : Measure (ι → ℝ)) : ∫ x, h x ∂ρ = (ρ S).toReal := by
    rw [show h = S.indicator (fun _ ↦ (1 : ℝ)) from rfl,
      integral_indicator hS.measurableSet, integral_const]
    simp [Measure.real]
  have hj : ∫⁻ x, ENNReal.ofReal (h x ^ 2) = volume S := by
    have he : (fun x ↦ ENNReal.ofReal (h x ^ 2)) = S.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext x
      by_cases hx : x ∈ S <;> simp [h, hx]
    rw [he, lintegral_indicator hS.measurableSet]
    simp
  have H := dual_bound ν μ hE h hm 1 R hb hr
  rw [hi, hi, hν, hμ, ENNReal.toReal_zero, sub_zero, sq_abs, hj,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at H
  exact H.trans (mul_le_mul_right (le_add_right le_rfl) _)

private theorem image_volume_bound (b' : ℝ) {K : Set (Pt I L M)} (hK : IsCompact K) :
    ∃ V : ℝ≥0∞, V ≠ ∞ ∧ ∀ D ∈ closedBall (0 : MatD I L M) b',
      volume (TD D '' K) + 1 ≤ V := by
  let S := (fun p : MatD I L M × Pt I L M ↦ TD p.1 p.2) ''
    (closedBall (0 : MatD I L M) b' ×ˢ K)
  have hS : IsCompact S :=
    ((isCompact_closedBall _ _).prod hK).image continuous_TD₂
  refine ⟨volume S + 1, ENNReal.add_ne_top.mpr
    ⟨hS.measure_lt_top.ne, ENNReal.one_ne_top⟩, ?_⟩
  intro D hD
  apply add_le_add_left
  apply measure_mono
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(D, x), ⟨hD, hx⟩, rfl⟩

private def disintegrates (ω : Measure (MatA I L M))
    (τ : Kernel (MatD I L M) (MatX I M)) : Prop :=
  ∀ f : MatA I L M × MatQ I L → ℝ≥0∞, Measurable f →
    ∫⁻ A, (∫⁻ Q in closedBall 0 1, f (A, Q)) ∂ω =
      ∫⁻ D, ∫⁻ X, f (glue X D, fun i ↦ D (Sum.inl i)) ∂τ D

private theorem transfer_ae (ω : Measure (MatA I L M))
    (τ : Kernel (MatD I L M) (MatX I M)) [IsSFiniteKernel τ]
    (hd : disintegrates ω τ) {P : MatA I L M → Prop} (hP : ∀ᵐ A ∂ω, P A) :
    ∀ᵐ D, ∀ᵐ X ∂τ D, P (glue X D) := by
  let B := toMeasurable ω {A | ¬ P A}
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have hB0 : ω B = 0 := by
    rw [show B = toMeasurable ω {A | ¬ P A} from rfl, measure_toMeasurable]
    exact hP
  let f := B.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hB
  have he := hd (fun p ↦ f p.1) (hf.comp measurable_fst)
  have hz : (∫⁻ A, (∫⁻ _Q : MatQ I L in closedBall 0 1, f A) ∂ω) = 0 := by
    apply lintegral_eq_zero_of_ae_zero
    have h : ∀ᵐ A ∂ω, A ∉ B := by
      rw [ae_iff]
      simpa using hB0
    filter_upwards [h] with A hA
    simp [f, hA]
  rw [he] at hz
  have hm : Measurable fun D ↦ ∫⁻ X, f (glue X D) ∂τ D := by
    have hfg : Measurable fun p : MatD I L M × MatX I M ↦ f (glue p.2 p.1) :=
      hf.comp (continuous_glue₂.measurable.comp (measurable_snd.prodMk measurable_fst))
    exact Measurable.lintegral_kernel_prod_right' (κ := τ) hfg
  have h₁ := (lintegral_eq_zero_iff hm).mp hz
  filter_upwards [h₁] with D hD
  have h₂ := (lintegral_eq_zero_iff (hf.comp (measurable_glue_fixed D))).mp hD
  filter_upwards [h₂] with X hX
  by_contra hn
  have hm' : glue X D ∈ B := subset_toMeasurable ω _ hn
  simp [f, hm'] at hX

private theorem bins_cost_bound (b θ ε CF lam κ₀ : ℝ) (hb : 0 < b)
    (hθ : 0 ≤ θ) (hj : θ < dm I) (hε : 0 < ε) (hCF : 0 ≤ CF)
    (hl : 0 < lam) (hl₁ : dm I - θ - ε < lam)
    (hk : 0 < κ₀) (hk₁ : κ₀ ≤ 1) (hl₂ : lam + 2 * κ₀ < dm I - θ)
    {K : Set (Pt I L M)} (hK2 : K ⊆ closedBall 0 (1 / 2))
    (ω : Measure (MatA I L M)) (hbox : ω (closedBall 0 b)ᶜ = 0)
    (σ : Kernel (MatA I L M) (Pt I L M)) [IsFiniteKernel σ]
    (hσ1 : ∀ A, σ A univ ≤ 1) (hσK : ∀ A, σ A Kᶜ = 0)
    (hrect : ∀ᵐ A ∂ω, ∀ᵐ x ∂σ A, ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ 1 →
      σ A {z | ‖PA A (z - x)‖ ≤ r ∧ ∀ i, |z (Sum.inl i) - x (Sum.inl i)| ≤ R} ≤
        ENNReal.ofReal (CF * r ^ (dm M - dm I + θ + ε) * R ^ (2 * dm I - θ))) :
    ∃ B : ℝ, 0 < B ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
      ∀ᵐ A ∂ω, ∫⁻ Q in closedBall (0 : MatQ I L) 1, ∫⁻ ξ,
        cost σ lam a A (toD A Q) ξ ≤ ENNReal.ofReal (B * a ^ (2 * κ₀)) := by
  obtain ⟨B₁, hB₁, hgauss⟩ := box_gauss (κ := I ⊕ L) (M := M)
    (dm M - dm I + θ + ε) (2 * dm I - θ) CF hCF
  obtain ⟨B, hB, hbins⟩ := trans_bins (I := I) (L := L) (M := M)
    b B₁ θ ε lam κ₀ hb hB₁.le hθ hj hε hl hl₁ hk hk₁ hl₂
  refine ⟨B, hB, ?_⟩
  intro a ha ha₁
  have hmem : ∀ᵐ A ∂ω, A ∈ closedBall 0 b := by
    rw [ae_iff]
    exact hbox
  filter_upwards [hmem, hrect] with A hA hr
  have hs : σ A (closedBall 0 (1 / 2))ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hK2) (hσK A)
  exact hbins (σ A) (by infer_instance) hs A hA
    (hgauss (σ A) (hσ1 A) hs A hr) a ha ha₁

private theorem cost_average (ω : Measure (MatA I L M))
    (τ : Kernel (MatD I L M) (MatX I M)) (hd : disintegrates ω τ)
    (σ : Kernel (MatA I L M) (Pt I L M)) [IsFiniteKernel σ]
    (lam a : ℝ) (B : ℝ≥0∞)
    (hB : ∀ᵐ A ∂ω, ∫⁻ Q in closedBall (0 : MatQ I L) 1, ∫⁻ ξ,
      cost σ lam a A (toD A Q) ξ ≤ B) :
    ∫⁻ D, ∫⁻ X, (∫⁻ ξ, cost σ lam a (glue X D) D ξ) ∂τ D ≤ B * ω univ := by
  let f := fun p : MatA I L M × MatQ I L ↦
    ∫⁻ ξ, cost σ lam a p.1 (toD p.1 p.2) ξ
  have hm : Measurable f := by
    apply Measurable.lintegral_prod_right
    exact measurable_cost σ lam a (measurable_fst.comp measurable_fst)
      (continuous_toD.measurable.comp measurable_fst) measurable_snd
  have he := hd f hm
  dsimp only [f] at he
  simp_rw [toD_glue] at he
  rw [← he]
  exact (lintegral_mono_ae hB).trans (lintegral_const B).le

private theorem zero_of_power_bound (z c : ℝ≥0∞) (hc : c ≠ ∞)
    (B p : ℝ) (hp : 0 < p)
    (h : ∀ a : ℝ, 0 < a → a ≤ 1 → z ≤ c * ENNReal.ofReal (B * a ^ p)) :
    z = 0 := by
  have hcont : Continuous fun a : ℝ ↦ ENNReal.ofReal (c.toReal * (B * a ^ p)) := by
    apply ENNReal.continuous_ofReal.comp
    exact continuous_const.mul (continuous_const.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr hp.le))
  have ht : Tendsto (fun a : ℝ ↦ ENNReal.ofReal (c.toReal * (B * a ^ p)))
      (𝓝[>] 0) (𝓝 0) := by
    have ht' := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [Real.zero_rpow hp.ne'] using ht'
  apply le_zero_iff.mp
  apply ge_of_tendsto ht
  have hI : Iic (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hI] with a ha ha₁
  change z ≤ ENNReal.ofReal (c.toReal * (B * a ^ p))
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc]
  exact h a ha ha₁

private noncomputable def fiberMass (ρ : Measure (MatX I M))
    (σ : Kernel (MatA I L M) (Pt I L M)) (D : MatD I L M) : ℝ≥0∞ :=
  ∫⁻ X, σ (glue X D) univ ∂ρ

private theorem fiber_mass_sq_le (ρ τ : Measure (MatX I M)) [IsFiniteMeasure ρ]
    (hρ : ρ ≤ τ)
    (σ : Kernel (MatA I L M) (Pt I L M)) [IsFiniteKernel σ]
    {K : Set (Pt I L M)} (hK : IsCompact K) (hσK : ∀ A, σ A Kᶜ = 0)
    (D : MatD I L M)
    (hnull : ∀ᵐ X ∂ρ, ∀ᵐ x ∂σ (glue X D), x ∈ nullPts (dm I) K (glue X D))
    (lam W : ℝ) (hW : 0 ≤ W) (V : ℝ≥0∞) (hV : volume (TD D '' K) + 1 ≤ V)
    (hw : ∀ ξ : Freq I M, ∫⁻ X, ENNReal.ofReal ((1 + ‖comp X ξ‖) ^ (-lam)) ∂ρ ≤
      ENNReal.ofReal W * ENNReal.ofReal ((1 + ‖ξ‖) ^ (-lam)))
    {a : ℝ} (ha : 0 < a) :
    fiberMass ρ σ D ^ 2 ≤ (ENNReal.ofReal W * V) *
      ∫⁻ X, (∫⁻ ξ, cost σ lam a (glue X D) D ξ) ∂τ := by
  letI := finite_nua ρ σ D ha
  have hdual := compact_dual (nu0 ρ σ D) (nua ρ σ D a)
    (hK.image (continuous_TD D)) (nu0_image ρ σ D hK hσK)
    (nua_image_eq_zero ρ σ D hK hnull ha)
  rw [nu0_mass] at hdual
  refine hdual.trans ?_
  have hE := energy_fiber_le ρ σ D lam W hW hw ha
  refine (mul_le_mul' hE hV).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_right (lintegral_mono' hρ (fun _ ↦ le_rfl)) _

private theorem restricted_mass_zero (b b' θ lam κ₀ B N : ℝ) (hb : 0 < b)
    (hθ : 0 ≤ θ) (hj : θ < dm I) (hl : 0 < lam) (hl' : lam < dm I - θ)
    (hk : 0 < κ₀) (hN : 0 ≤ N)
    {K : Set (Pt I L M)} (hK : IsCompact K)
    (ω : Measure (MatA I L M)) [IsFiniteMeasure ω]
    (τ : Kernel (MatD I L M) (MatX I M)) [IsSFiniteKernel τ]
    (hd : disintegrates ω τ)
    (ρ : MatD I L M → Measure (MatX I M)) (hρ : ∀ D, ρ D ≤ τ D)
    (hbox : ∀ D, ρ D (closedBall 0 b)ᶜ = 0)
    (hout : ∀ D, D ∉ closedBall 0 b' → ρ D = 0)
    (hgr : ∀ D, Growth (ρ D) (dm M * dm I - θ) N)
    (σ : Kernel (MatA I L M) (Pt I L M)) [IsFiniteKernel σ]
    (hσK : ∀ A, σ A Kᶜ = 0)
    (hnull : ∀ᵐ A ∂ω, ∀ᵐ x ∂σ A, x ∈ nullPts (dm I) K A)
    (hB : ∀ a : ℝ, 0 < a → a ≤ 1 →
      ∀ᵐ A ∂ω, ∫⁻ Q in closedBall (0 : MatQ I L) 1, ∫⁻ ξ,
        cost σ lam a A (toD A Q) ξ ≤ ENNReal.ofReal (B * a ^ (2 * κ₀))) :
    (∫⁻ D, fiberMass (ρ D) σ D ^ 2) = 0 := by
  obtain ⟨W, hW, hw⟩ := weight_comp_le (I := I) (M := M) b N θ lam hb hN hθ hj hl hl'
  obtain ⟨V, hV, hv⟩ := image_volume_bound b' hK
  obtain ⟨U, _, hu⟩ := mass_le_mat (M := M) (κ := I) b N (dm M * dm I - θ)
  have hf (D) : IsFiniteMeasure (ρ D) :=
    ⟨lt_of_le_of_lt (hu _ (hbox D) (hgr D)) ENNReal.ofReal_lt_top⟩
  have hn := transfer_ae ω τ hd hnull
  let c := ENNReal.ofReal W * V * ω univ
  have hc : c ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV) (measure_ne_top _ _)
  apply zero_of_power_bound _ c hc B (2 * κ₀) (by positivity)
  intro a ha ha₁
  have hpt : ∀ᵐ D, fiberMass (ρ D) σ D ^ 2 ≤ (ENNReal.ofReal W * V) *
      ∫⁻ X, (∫⁻ ξ, cost σ lam a (glue X D) D ξ) ∂τ D := by
    filter_upwards [hn] with D hD
    by_cases hm : D ∈ closedBall 0 b'
    · letI := hf D
      have hn' : ∀ᵐ X ∂ρ D, ∀ᵐ x ∂σ (glue X D),
          x ∈ nullPts (dm I) K (glue X D) := by
        rw [ae_iff] at hD ⊢
        exact le_zero_iff.mp ((hρ D _).trans hD.le)
      exact fiber_mass_sq_le (ρ D) (τ D) (hρ D) σ hK hσK D hn' lam W hW.le
        V (hv D hm) (hw _ (hbox D) (hgr D)) ha
    · simp [hout D hm, fiberMass]
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV)]
  refine (mul_le_mul_right (cost_average ω τ hd σ lam a _ (hB a ha ha₁)) _).trans ?_
  dsimp [c]
  exact le_of_eq (by ac_rfl)

private theorem measurable_restricted_mass
    (τ : Kernel (MatD I L M) (MatX I M)) [IsSFiniteKernel τ]
    (σ : Kernel (MatA I L M) (Pt I L M))
    {G : Set (MatD I L M × MatX I M)} (hG : MeasurableSet G) :
    Measurable fun D ↦ fiberMass ((τ D).restrict {X | (D, X) ∈ G}) σ D := by
  let f := fun p : MatD I L M × MatX I M ↦ σ (glue p.2 p.1) univ
  have hf : Measurable f := (σ.measurable_coe MeasurableSet.univ).comp
    (continuous_glue₂.measurable.comp (measurable_snd.prodMk measurable_fst))
  have he (D : MatD I L M) :
      fiberMass ((τ D).restrict {X | (D, X) ∈ G}) σ D =
        ∫⁻ X, G.indicator f (D, X) ∂τ D := by
    have hs : MeasurableSet {X | (D, X) ∈ G} :=
      hG.preimage (measurable_const.prodMk measurable_id)
    rw [fiberMass, ← lintegral_indicator hs]
    apply lintegral_congr
    intro X
    by_cases hx : (D, X) ∈ G <;> simp [hx, f]
  simp_rw [he]
  exact Measurable.lintegral_kernel_prod_right' (κ := τ) (hf.indicator hG)

private theorem exhaust_mass
    (τ : Kernel (MatD I L M) (MatX I M)) [IsSFiniteKernel τ]
    (σ : Kernel (MatA I L M) (Pt I L M))
    (G : ℕ → Set (MatD I L M × MatX I M)) (hG : ∀ n, MeasurableSet (G n))
    (hcover : ∀ᵐ D, τ D {X | ∀ n, (D, X) ∉ G n} = 0)
    (hz : ∀ n, (∫⁻ D, fiberMass ((τ D).restrict {X | (D, X) ∈ G n}) σ D ^ 2) = 0) :
    (∫⁻ D, ∫⁻ X, σ (glue X D) univ ∂τ D) = 0 := by
  have hn (n : ℕ) : ∀ᵐ D,
      fiberMass ((τ D).restrict {X | (D, X) ∈ G n}) σ D ^ 2 = 0 :=
    (lintegral_eq_zero_iff ((measurable_restricted_mass τ σ (hG n)).pow_const 2)).mp (hz n)
  apply lintegral_eq_zero_of_ae_zero
  filter_upwards [hcover, ae_all_iff.mpr hn] with D hD hD'
  have hm : Measurable fun X ↦ σ (glue X D) univ :=
    (σ.measurable_coe MeasurableSet.univ).comp (measurable_glue_fixed D)
  have he (n : ℕ) : ∀ᵐ X ∂τ D, (D, X) ∈ G n → σ (glue X D) univ = 0 := by
    have hs : MeasurableSet {X | (D, X) ∈ G n} :=
      (hG n).preimage (measurable_const.prodMk measurable_id)
    apply (ae_restrict_iff' hs).mp
    apply (lintegral_eq_zero_iff hm).mp
    exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp (hD' n)
  have hc : ∀ᵐ X ∂τ D, ∃ n, (D, X) ∈ G n := by
    rw [ae_iff]
    simpa only [not_exists] using hD
  apply lintegral_eq_zero_of_ae_zero
  filter_upwards [hc, ae_all_iff.mpr he] with X hX hX'
  obtain ⟨n, hn⟩ := hX
  exact hX' n hn

private theorem zero_of_disintegration
    (ω : Measure (MatA I L M))
    (τ : Kernel (MatD I L M) (MatX I M)) (hd : disintegrates ω τ)
    (σ : Kernel (MatA I L M) (Pt I L M))
    (hz : (∫⁻ D, ∫⁻ X, σ (glue X D) univ ∂τ D) = 0) :
    ∀ᵐ A ∂ω, σ A = 0 := by
  have hm := σ.measurable_coe MeasurableSet.univ
  have he := hd (fun p ↦ σ p.1 univ) (hm.comp measurable_fst)
  rw [he.symm] at hz
  have hv : volume (closedBall (0 : MatQ I L) 1) ≠ 0 :=
    (measure_closedBall_pos volume _ (by norm_num : (0 : ℝ) < 1)).ne'
  have he' (A : MatA I L M) :
      (∫⁻ _Q : MatQ I L in closedBall 0 1, σ A univ) =
        σ A univ * volume (closedBall (0 : MatQ I L) 1) := by
    simp
  simp_rw [he'] at hz
  have ha := (lintegral_eq_zero_iff (hm.mul measurable_const)).mp hz
  filter_upwards [ha] with A hA
  have hu := (mul_eq_zero.mp hA).resolve_right hv
  exact Measure.measure_univ_eq_zero.mp hu

private theorem slice_single (b C θ' θ : ℝ) (hb : 0 < b) (hC : 0 ≤ C)
    (h0 : 0 ≤ θ') (h1 : θ' < θ) (h2 : θ < dm I)
    (ω : Measure (MatA I L M)) [IsFiniteMeasure ω] (hbox : ω (closedBall 0 b)ᶜ = 0)
    (hgr : Growth ω (dm M * dm (I ⊕ L) - θ') C) :
    ∃ (τ : Kernel (MatD I L M) (MatX I M))
      (G : ℕ → Set (MatD I L M × MatX I M)) (b' : ℝ),
      IsSFiniteKernel τ ∧ (∀ n, MeasurableSet (G n)) ∧
      (∀ D, τ D (closedBall 0 b)ᶜ = 0) ∧
      (∀ D, D ∉ closedBall 0 b' → τ D = 0) ∧ disintegrates ω τ ∧
      (∀ᵐ D, τ D {X | ∀ n, (D, X) ∉ G n} = 0) ∧
      ∀ n D, Growth ((τ D).restrict {X | (D, X) ∈ G n})
        (dm M * dm I - θ) n := by
  obtain ⟨τ₀, G₀, b', hτ, hG, _, hb₀, hout, hd, hc, hg⟩ :=
    slice (I := I) (L := L) (M := M) b C θ' θ hb hC h0 h1 h2
      (Measure.dirac ()) (Kernel.const Unit ω) (by simpa) (by simpa)
  let j := fun D : MatD I L M ↦ ((), D)
  have hj : Measurable j := measurable_const.prodMk measurable_id
  let τ := τ₀.comap j hj
  let G := fun n ↦ {p : MatD I L M × MatX I M | (j p.1, p.2) ∈ G₀ n}
  letI := hτ
  refine ⟨τ, G, b', by unfold τ; infer_instance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (hG n).preimage ((hj.comp measurable_fst).prodMk measurable_snd)
  · exact fun D ↦ hb₀ (j D)
  · exact fun D hD ↦ hout (j D) hD
  · intro f hf
    have he := hd (fun p ↦ f p.2) (hf.comp measurable_snd)
    simpa [τ, j] using he
  · simpa [τ, G, j] using hc
  · intro n D X u hu hu'
    rw [Measure.restrict_apply measurableSet_closedBall, inter_comm]
    exact hg n (j D) X u hu hu'

set_option maxHeartbeats 1200000 in
theorem no_null_of_rect (b C θ' θ ε CF : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (h0 : 0 ≤ θ') (h1 : θ' < θ)
    (h2 : θ < dm I) (hε : 0 < ε) (hCF : 0 ≤ CF) {K : Set ((I ⊕ L) ⊕ M → ℝ)} (hK : IsCompact K)
    (hK2 : K ⊆ closedBall 0 (1 / 2))
    (ω : Measure (M → I ⊕ L → ℝ)) [IsFiniteMeasure ω] (hbox : ω (closedBall 0 b)ᶜ = 0)
    (hgr : Growth ω (dm M * dm (I ⊕ L) - θ') C)
    (σ : Kernel (M → I ⊕ L → ℝ) ((I ⊕ L) ⊕ M → ℝ)) (hσ1 : ∀ A, σ A univ ≤ 1)
    (hσK : ∀ A, σ A Kᶜ = 0) (hnull : ∀ᵐ A ∂ω, ∀ᵐ x ∂σ A, x ∈ nullPts (dm I) K A)
    (hrect : ∀ᵐ A ∂ω, ∀ᵐ x ∂σ A, ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ 1 →
      σ A {z | ‖PA A (z - x)‖ ≤ r ∧ ∀ i, |z (Sum.inl i) - x (Sum.inl i)| ≤ R} ≤
        ENNReal.ofReal (CF * r ^ (dm M - dm I + θ + ε) * R ^ (2 * dm I - θ))) :
    ∀ᵐ A ∂ω, σ A = 0 := by
  have hθ : 0 ≤ θ := h0.trans h1.le
  letI : IsFiniteKernel σ := ⟨1, ENNReal.one_lt_top, hσ1⟩
  obtain ⟨lam, κ₀, hl, hl₁, hk, hk₁, hl₂⟩ := choose_exponents (dm I) θ ε h2 hε
  obtain ⟨B, _, hB⟩ := bins_cost_bound b θ ε CF lam κ₀ hb hθ h2 hε hCF hl hl₁
    hk hk₁ hl₂ hK2 ω hbox σ hσ1 hσK hrect
  obtain ⟨τ, G, b', hτ, hG, hτbox, hout, hd, hc, hg⟩ :=
    slice_single b C θ' θ hb hC h0 h1 h2 ω hbox hgr
  letI := hτ
  apply zero_of_disintegration ω τ hd σ
  apply exhaust_mass τ σ G hG hc
  intro n
  let ρ := fun D ↦ (τ D).restrict {X | (D, X) ∈ G n}
  have hρ (D) : ρ D ≤ τ D := Measure.restrict_le_self
  have hbρ (D) : ρ D (closedBall 0 b)ᶜ = 0 :=
    le_zero_iff.mp ((hρ D _).trans (hτbox D).le)
  have hoρ (D) (hD : D ∉ closedBall 0 b') : ρ D = 0 := by
    simp [ρ, hout D hD]
  exact restricted_mass_zero b b' θ lam κ₀ B n hb hθ h2 hl (by linarith) hk
    (by positivity) hK ω τ hd ρ hρ hbρ hoρ (hg n) σ hσK hnull hB

end NullSec
