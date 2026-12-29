-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Slice
public import NullSections.PtAverage
public import NullSections.PtBad
public import NullSections.PtConclude
public import NullSections.Cap

/-!
# The point is fixed first

Measures on the matrices whose sections through a given point are null.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

private abbrev Pt (I L M : Type*) := (I ⊕ L) ⊕ M → ℝ
private abbrev Mid (I M : Type*) := I ⊕ M → ℝ
private abbrev MatD (I L M : Type*) := I ⊕ M → L → ℝ
private abbrev MatX (I M : Type*) := M → I → ℝ

private noncomputable def decay (k : ℝ) (i : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(k * i))

private lemma decay_pos (k : ℝ) (i : ℕ) : 0 < decay k i := by
  unfold decay
  positivity

private lemma decay_pow (k : ℝ) (i : ℕ) :
    decay k i = ((2 : ℝ) ^ (-k)) ^ i := by
  unfold decay
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [neg_mul]

private lemma decay_summable {k : ℝ} (hk : 0 < k) : Summable (decay k) := by
  have h : (2 : ℝ) ^ (-k) < 1 := by
    calc
      _ < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero _
  simp_rw [funext (decay_pow k)]
  exact summable_geometric_of_lt_one (by positivity) h

private lemma decay_tendsto {k : ℝ} (hk : 0 < k) :
    Tendsto (decay k) atTop (𝓝 0) :=
  (decay_summable hk).tendsto_atTop_zero

private lemma decay_tsum_ne_top {k : ℝ} (hk : 0 < k) :
    (∑' i, ENNReal.ofReal (decay k i)) ≠ ∞ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ (decay_pos k i).le)
    (decay_summable hk)]
  exact ENNReal.ofReal_ne_top

private lemma finite_ae {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {f : S → ℝ≥0∞} (hf : Measurable f) (h : ∫⁻ x, f x ∂μ ≠ ∞) :
    ∀ᵐ x ∂μ, f x ≠ ∞ := by
  have h' : ∀ᵐ x ∂μ, f x < ∞ := by
    first
    | exact ae_lt_top hf h
    | exact ae_lt_top' hf h
    | exact ae_lt_top hf.aemeasurable h
    | exact ae_lt_top' hf.aemeasurable h
  exact h'.mono fun _ hx ↦ hx.ne

private lemma ae_decay_sum {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (f : ℕ → S → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    {k : ℝ} (hk : 0 < k) {A : ℝ≥0∞} (hA : A ≠ ∞)
    (h : ∀ i, ∫⁻ x, f i x ∂μ ≤ ENNReal.ofReal (decay k i) * A) :
    ∀ᵐ x ∂μ, (∑' i, f i x) ≠ ∞ := by
  have hm : Measurable (fun x ↦ ∑' i, f i x) := by
    simp only [ENNReal.tsum_eq_iSup_nat]
    apply Measurable.iSup
    intro n
    fun_prop
  apply finite_ae hm
  rw [lintegral_tsum (fun i ↦ (hf i).aemeasurable)]
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h)
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_ne_top (decay_tsum_ne_top hk) hA

private lemma ae_grid_sum {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (f : ℕ → ℕ → S → ℝ≥0∞) (hf : ∀ i l, Measurable (f i l))
    {k : ℝ} (hk : 0 < k) {A : ℝ≥0∞} (hA : A ≠ ∞)
    (h : ∀ i l : ℕ, l ≤ 2 * i →
      ∫⁻ x, f i l x ∂μ ≤ ENNReal.ofReal (decay k i) *
        (ENNReal.ofReal (decay k l) * A)) :
    ∀ᵐ x ∂μ, (∑' i, ∑ l ∈ Finset.range (2 * i + 1), f i l x) ≠ ∞ := by
  let T := ∑' l, ENNReal.ofReal (decay k l)
  have hT : T ≠ ∞ := decay_tsum_ne_top hk
  apply ae_decay_sum μ (fun i x ↦ ∑ l ∈ Finset.range (2 * i + 1), f i l x)
    (fun i ↦ by fun_prop) hk (ENNReal.mul_ne_top hT hA)
  intro i
  rw [lintegral_finsetSum _ (fun l _ ↦ hf i l)]
  calc
    _ ≤ ∑ l ∈ Finset.range (2 * i + 1),
        ENNReal.ofReal (decay k i) * (ENNReal.ofReal (decay k l) * A) := by
          apply Finset.sum_le_sum
          intro l hl
          exact h i l (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
    _ ≤ ∑' l, ENNReal.ofReal (decay k i) * (ENNReal.ofReal (decay k l) * A) :=
      ENNReal.sum_le_tsum _
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

private lemma error_decay {k β : ℝ} (hkβ : 3 * k ≤ β) (i : ℕ) :
    decay k i ^ (-(2 : ℝ)) * decay β i ≤ decay k i := by
  unfold decay
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right hkβ (Nat.cast_nonneg (α := ℝ) i)]

private lemma ae_mol_error (Ψ : (ι → ℝ) → ℂ) (h : (ι → ℝ) → ℝ)
    (hm : Measurable h) (hc : ∀ i, Continuous (mol Ψ i h))
    {C k β : ℝ} (hC : 0 < C) (hk : 0 < k) (hkβ : 3 * k ≤ β)
    {E : ℝ≥0∞} (hE : E ≠ ∞)
    (he : ∀ i, ∫⁻ y, ‖mol Ψ i h y - (h y : ℂ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (C * decay β i) * E) :
    ∀ᵐ y, ∀ᶠ i in atTop, ‖mol Ψ i h y - (h y : ℂ)‖ ≤ decay k i := by
  let F (i : ℕ) (y : ι → ℝ) :=
    ENNReal.ofReal (decay k i ^ (-(2 : ℝ))) * ‖mol Ψ i h y - (h y : ℂ)‖ₑ ^ 2
  have hmF : ∀ i, Measurable (F i) := by
    intro i
    have hi := (hc i).measurable
    unfold F
    fun_prop
  have hF : ∀ i, ∫⁻ y, F i y ≤
      ENNReal.ofReal (decay k i) * (ENNReal.ofReal C * E) := by
    intro i
    have hi := (hc i).measurable
    have hp := decay_pos k i
    unfold F
    rw [lintegral_const_mul _ (by fun_prop)]
    calc
      _ ≤ ENNReal.ofReal (decay k i ^ (-(2 : ℝ))) *
          (ENNReal.ofReal (C * decay β i) * E) :=
        mul_le_mul_right (he i) _
      _ ≤ _ := by
        simp only [← mul_assoc]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hp.le]
        refine mul_le_mul_left ?_ E
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = (decay k i ^ (-(2 : ℝ)) * decay β i) * C := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (error_decay hkβ i) hC.le
  filter_upwards [ae_decay_sum volume F hmF hk
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE) hF] with y hy
  have ht : Tendsto (fun i ↦ F i y) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with i hi
  have hp := decay_pos k i
  by_contra! hn
  apply (not_le_of_gt hi)
  have hone : (1 : ℝ≥0∞) =
      ENNReal.ofReal (decay k i ^ (-(2 : ℝ))) * ENNReal.ofReal (decay k i) ^ 2 := by
    rw [← ENNReal.ofReal_pow hp.le, ← ENNReal.ofReal_mul (by positivity),
      Real.rpow_neg hp.le, Real.rpow_two, inv_mul_cancel₀ (by positivity),
      ENNReal.ofReal_one]
  rw [hone]
  unfold F
  have hn' : ENNReal.ofReal (decay k i) ≤ ‖mol Ψ i h y - (h y : ℂ)‖ₑ := by
    rw [← ENNReal.ofReal_toReal
      (show ‖mol Ψ i h y - (h y : ℂ)‖ₑ ≠ ∞ by finiteness)]
    exact ENNReal.ofReal_le_ofReal hn.le
  exact mul_le_mul_right (pow_le_pow_left₀ (by positivity) hn' 2) _

private lemma dyadic_ratio (i l : ℕ) :
    (2 : ℝ) ^ i * ((2 : ℝ)⁻¹ ^ l) = (2 : ℝ) ^ ((i : ℝ) - l) := by
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast,
    Real.rpow_natCast, inv_pow, div_eq_mul_inv]

private lemma dyadic_small {k : ℝ} (hk : k ≤ 1) {i l : ℕ} (hl : 2 * i < l) :
    (2 : ℝ) ^ i * ((2 : ℝ)⁻¹ ^ l) ≤ decay k i := by
  rw [dyadic_ratio]
  unfold decay
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hl' : 2 * (i : ℝ) < l := by exact_mod_cast hl
  nlinarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) i)]

private lemma dyadic_factor {C θ j k β : ℝ} (hC : 0 < C) (hθ : 0 ≤ θ)
    (hj : θ ≤ j) (hk : 0 < k) (hkβ : (θ + 5) * k ≤ β)
    (i l : ℕ) (hl : l ≤ 2 * i) :
    (max 1 (C * 2 ^ i * ((2 : ℝ)⁻¹ ^ l) / decay k i)) ^ θ *
        decay k i ^ (-(2 : ℝ)) *
        min 1 ((2 : ℝ) ^ (((l : ℝ) - i) * j)) * decay β i ≤
      (max 1 C) ^ θ * (decay k i * decay k l) := by
  let m := max 0 ((i : ℝ) - l)
  have hm : 0 ≤ m := le_max_left _ _
  have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
  have hC' : 0 < max 1 C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hratio :
      C * 2 ^ i * ((2 : ℝ)⁻¹ ^ l) / decay k i =
        C * (2 : ℝ) ^ ((i : ℝ) - l + k * i) := by
    rw [mul_assoc, dyadic_ratio, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    unfold decay
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_assoc]
  have hmax : max 1 (C * 2 ^ i * ((2 : ℝ)⁻¹ ^ l) / decay k i) ≤
      max 1 C * (2 : ℝ) ^ (m + k * i) := by
    rw [hratio]
    apply max_le
    · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _)
        (Real.one_le_rpow (by norm_num) (by positivity))
    · apply mul_le_mul (le_max_right _ _) _ (by positivity) hC'.le
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (add_le_add_left (le_max_right _ _) _)
  have hmin : min 1 ((2 : ℝ) ^ (((l : ℝ) - i) * j)) ≤
      (2 : ℝ) ^ (-(m * θ)) := by
    by_cases h : (i : ℝ) ≤ l
    · have hm0 : m = 0 := max_eq_left (sub_nonpos.mpr h)
      rw [hm0, zero_mul, neg_zero, Real.rpow_zero]
      exact min_le_left _ _
    · have hm' : m = (i : ℝ) - l := max_eq_right (sub_nonneg.mpr (le_of_not_ge h))
      apply le_trans (min_le_right _ _)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [hm']
      nlinarith [mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr (le_of_not_ge h))]
  have hp := decay_pos k i
  have hp' := decay_pos β i
  calc
    _ ≤ (max 1 C * (2 : ℝ) ^ (m + k * i)) ^ θ *
          decay k i ^ (-(2 : ℝ)) * (2 : ℝ) ^ (-(m * θ)) * decay β i := by
            gcongr
    _ ≤ _ := by
      unfold decay
      rw [Real.mul_rpow hC'.le (by positivity),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [mul_assoc]
      simp only [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hl' : (l : ℝ) ≤ 2 * i := by exact_mod_cast hl
      nlinarith [mul_le_mul_of_nonneg_right hkβ hi,
        mul_le_mul_of_nonneg_left hl' hk.le]

private lemma continuous_up :
    Continuous (fun p : MatX I M × (I → ℝ) ↦ up p.1 p.2) := by
  apply continuous_pi
  intro a
  cases a with
  | inl i =>
    simp only [up, Sum.elim_inl]
    fun_prop
  | inr a =>
    simp only [up, Sum.elim_inr]
    fun_prop

private lemma up_smul (X : MatX I M) (a : ℝ) (v : I → ℝ) :
    up X (a • v) = a • up X v := by
  funext j
  cases j with
  | inl i => rfl
  | inr m =>
    simp only [up, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma planeAvg_lip_bound {χ : (I → ℝ) → ℝ} (hχ : IsBump χ)
    (X : MatX I M) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (f : Mid I M → ℂ) (L a : ℝ), 0 ≤ L → 0 ≤ a →
      (∀ y y', ‖f y - f y'‖ ≤ L * ‖y - y'‖) →
      ∀ y, ‖planeAvg χ a X f y‖ ≤ ‖f y‖ + L * (a * R) := by
  have hu : Continuous (up X) :=
    continuous_up.comp (continuous_const.prodMk continuous_id)
  obtain ⟨R, hR⟩ := (isCompact_closedBall (0 : I → ℝ) 1).exists_bound_of_continuousOn
    hu.continuousOn
  have hR0 : 0 ≤ R :=
    (norm_nonneg _).trans (hR 0 (mem_closedBall_self (by norm_num)))
  refine ⟨R, hR0, ?_⟩
  intro f L a hL ha hf y
  have hcompact : HasCompactSupport χ := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : I → ℝ) 1)
    intro v hv
    by_contra hn
    exact hv (hχ.2.2.1 v hn)
  have hint : Integrable χ := hχ.1.continuous.integrable_of_hasCompactSupport hcompact
  let B := ‖f y‖ + L * (a * R)
  have hb : ∀ v, ‖(χ v : ℂ) * f (y + up X (a • v))‖ ≤ χ v * B := by
    intro v
    by_cases hv : v ∈ closedBall 0 1
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ.2.1 v)]
      apply mul_le_mul_of_nonneg_left _ (hχ.2.1 v)
      calc
        _ ≤ ‖f y‖ + ‖f (y + up X (a • v)) - f y‖ := by
          rw [add_comm ‖f y‖]
          simpa only [sub_add_cancel] using
            norm_add_le (f (y + up X (a • v)) - f y) (f y)
        _ ≤ ‖f y‖ + L * ‖y + up X (a • v) - y‖ :=
          add_le_add_right (hf _ _) _
        _ ≤ B := by
          rw [add_sub_cancel_left, up_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
          unfold B
          gcongr
          exact hR v hv
    · simp [hχ.2.2.1 v hv]
  unfold planeAvg
  calc
    _ ≤ ∫ v, χ v * B :=
      norm_integral_le_of_norm_le (hint.mul_const B) (Eventually.of_forall hb)
    _ = B := by rw [integral_mul_const, hχ.2.2.2, one_mul]

private lemma measurable_mol {S : Type*} [MeasurableSpace S]
    {Ψ : (ι → ℝ) → ℂ} (hΨ : Continuous Ψ)
    {h : S × (ι → ℝ) → ℝ} (hh : Measurable h) (i : ℕ) :
    Measurable (fun p : S × (ι → ℝ) ↦ mol Ψ i (fun z ↦ h (p.1, z)) p.2) := by
  have hm : Measurable (fun p : (S × (ι → ℝ)) × (ι → ℝ) ↦
      (((2 : ℝ) ^ (i * dm ι) : ℝ) : ℂ) *
      Ψ (fun j ↦ 2 ^ i * (p.1.2 j - p.2 j)) * (h (p.1.1, p.2) : ℂ)) := by
    have hΨ' := hΨ.measurable
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right.measurable

private lemma measurable_planeAvg {S : Type*} [MeasurableSpace S]
    {χ : (I → ℝ) → ℝ} (hχ : IsBump χ) (a : ℝ)
    {X : S → MatX I M} (hX : Measurable X)
    {y : S → Mid I M} (hy : Measurable y)
    {f : S × Mid I M → ℂ} (hf : Measurable f) :
    Measurable (fun s ↦ planeAvg χ a (X s) (fun w ↦ f (s, w)) (y s)) := by
  have hv : Measurable (fun p : S × (I → ℝ) ↦ a • p.2) := by
    fun_prop
  have hu : Measurable (fun p : S × (I → ℝ) ↦ up (X p.1) (a • p.2)) :=
    continuous_up.measurable.comp ((hX.comp measurable_fst).prodMk hv)
  have hm : Measurable (fun p : S × (I → ℝ) ↦
      (χ p.2 : ℂ) * f (p.1, y p.1 + up (X p.1) (a • p.2))) := by
    have hχ' := hχ.1.continuous.measurable
    have hf' := hf.comp (measurable_fst.prodMk ((hy.comp measurable_fst).add hu))
    exact (Complex.continuous_ofReal.measurable.comp
      (hχ'.comp measurable_snd)).mul hf'
  exact hm.stronglyMeasurable.integral_prod_right.measurable

private noncomputable def piece (Ψ : (ι → ℝ) → ℂ) (h : (ι → ℝ) → ℝ)
    (i : ℕ) (y : ι → ℝ) : ℂ :=
  mol Ψ (i + 1) h y - mol Ψ i h y

private def Good (χ : (I → ℝ) → ℝ) (Ψ : Mid I M → ℂ) (k : ℝ)
    (h : Mid I M → ℝ) (y : Mid I M) (X : MatX I M) : Prop :=
  h y ≠ 0 ∧
  (∃ n : ℕ, ∀ i : ℕ, i < n ∨ ‖mol Ψ i h y - (h y : ℂ)‖ ≤ decay k i) ∧
  ∃ B n : ℕ, ∀ i l : ℕ, i < n ∨
    ‖planeAvg χ ((2 : ℝ)⁻¹ ^ l) X (piece Ψ h i) y‖ ≤ (B : ℝ) * decay k i

private lemma measurableSet_good {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {χ : (I → ℝ) → ℝ} (hχ : IsBump χ)
    {Ψ : Mid I M → ℂ} (hΨ : Continuous Ψ) (k : ℝ)
    {h : T × Mid I M → ℝ} (hh : Measurable h)
    {D : S → T} (hD : Measurable D)
    {y : S → Mid I M} (hy : Measurable y)
    {X : S → MatX I M} (hX : Measurable X) :
    MeasurableSet {s | Good χ Ψ k (fun w ↦ h (D s, w)) (y s) (X s)} := by
  have hv := hh.comp (hD.prodMk hy)
  have hm (i : ℕ) :
      Measurable (fun s ↦ mol Ψ i (fun w ↦ h (D s, w)) (y s)) :=
    (measurable_mol hΨ hh i).comp (hD.prodMk hy)
  have hf (i : ℕ) :
      Measurable (fun p : S × Mid I M ↦ piece Ψ (fun w ↦ h (D p.1, w)) i p.2) := by
    have hp := (hD.comp measurable_fst).prodMk
      (measurable_snd : Measurable (Prod.snd : S × Mid I M → _))
    exact ((measurable_mol hΨ hh (i + 1)).comp hp).sub
      ((measurable_mol hΨ hh i).comp hp)
  unfold Good
  simp only [setOf_and, setOf_exists, setOf_forall, setOf_or]
  refine (measurableSet_eq_fun hv measurable_const).compl.inter
    ((MeasurableSet.iUnion fun n ↦ MeasurableSet.iInter fun i ↦ ?_).inter
      (MeasurableSet.iUnion fun B ↦ MeasurableSet.iUnion fun n ↦
        MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦ ?_))
  · apply MeasurableSet.union
    · by_cases hi : i < n <;> simp [hi]
    · exact measurableSet_le
        ((hm i).sub (Complex.continuous_ofReal.measurable.comp hv)).norm measurable_const
  · apply MeasurableSet.union
    · by_cases hi : i < n <;> simp [hi]
    · exact measurableSet_le
        (measurable_planeAvg hχ ((2 : ℝ)⁻¹ ^ l) hX hy (hf i)).norm measurable_const

private lemma good_not_null {K : Set (Pt I L M)} (hK : IsCompact K)
    {χ : (I → ℝ) → ℝ} (hχ : IsBump χ)
    {Ψ : Mid I M → ℂ} {k C : ℝ} (hk : 0 < k)
    (D : MatD I L M) (h : Mid I M → ℝ)
    (hc : ∀ i, Continuous (mol Ψ i h))
    (hb : ∀ i y, ‖mol Ψ i h y‖ ≤ C)
    (hoff : ∀ y, y ∉ TD D '' K → Tendsto (fun i ↦ mol Ψ i h y) atTop (𝓝 0))
    (x : Pt I L M) (X : MatX I M)
    (hx : x ∈ nullPts (dm I) K (glue X D)) :
    ¬ Good χ Ψ k h (TD D x) X := by
  rintro ⟨hne, ⟨n, hn⟩, B, n', hn'⟩
  have hlim : Tendsto (fun i ↦ mol Ψ i h (TD D x)) atTop (𝓝 (h (TD D x) : ℂ)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [dist_eq_norm]
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ (decay_tendsto hk)
    filter_upwards [eventually_ge_atTop n] with i hi
    exact (hn i).resolve_left (not_lt.mpr hi)
  apply hne
  refine null_zero hK X D hx hχ Ψ h C B k hk hc hb hoff hlim ⟨n', ?_⟩
  intro i hi l
  exact (hn' i l).resolve_left (not_lt.mpr hi)

private lemma small_scales {χ : (I → ℝ) → ℝ} (hχ : IsBump χ)
    {Ψ : Mid I M → ℂ} {h : Mid I M → ℝ} {k C : ℝ}
    (hk : 0 < k) (hk1 : k ≤ 1) (hC : 0 < C)
    (hlip : ∀ i y y', ‖piece Ψ h i y - piece Ψ h i y'‖ ≤
      C * 2 ^ i * ‖y - y'‖)
    (y : Mid I M) (X : MatX I M)
    (hy : ∀ᶠ i in atTop, ‖mol Ψ i h y - (h y : ℂ)‖ ≤ decay k i)
    (hlarge : ∀ᶠ i in atTop, ∀ l : ℕ, l ≤ 2 * i →
      ‖planeAvg χ ((2 : ℝ)⁻¹ ^ l) X (piece Ψ h i) y‖ ≤ decay k i)
    (hne : h y ≠ 0) :
    Good χ Ψ k h y X := by
  obtain ⟨R, hR, hbound⟩ := planeAvg_lip_bound hχ X
  obtain ⟨B, hB⟩ := exists_nat_gt (2 + C * R)
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hy.and hlarge)
  refine ⟨hne, ⟨n, fun i ↦ or_iff_not_imp_left.mpr fun hi ↦
    (hn i (le_of_not_gt hi)).1⟩, B, n, ?_⟩
  intro i l
  by_cases hi : i < n
  · exact Or.inl hi
  right
  have hi' := le_of_not_gt hi
  have hp := decay_pos k i
  by_cases hl : l ≤ 2 * i
  · apply le_trans ((hn i hi').2 l hl)
    exact le_mul_of_one_le_left hp.le (by nlinarith [mul_nonneg hC.le hR])
  have hstep : decay k (i + 1) ≤ decay k i := by
    unfold decay
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have hpiece : ‖piece Ψ h i y‖ ≤ 2 * decay k i := by
    unfold piece
    calc
      _ ≤ ‖mol Ψ (i + 1) h y - (h y : ℂ)‖ +
          ‖mol Ψ i h y - (h y : ℂ)‖ := by
            simpa only [dist_eq_norm, norm_sub_rev] using
              dist_triangle (mol Ψ (i + 1) h y) (h y : ℂ) (mol Ψ i h y)
      _ ≤ decay k i + decay k i :=
        add_le_add (((hn (i + 1) (by omega)).1).trans hstep) (hn i hi').1
      _ = _ := by ring
  apply le_trans (hbound (piece Ψ h i) (C * 2 ^ i) ((2 : ℝ)⁻¹ ^ l)
    (by positivity) (by positivity) (hlip i) y)
  calc
    _ ≤ 2 * decay k i + C * R * decay k i := by
      apply add_le_add hpiece
      calc
        _ = C * R * ((2 : ℝ) ^ i * ((2 : ℝ)⁻¹ ^ l)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (dyadic_small hk1 (lt_of_not_ge hl)) (by positivity)
    _ = (2 + C * R) * decay k i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hB.le hp.le

private noncomputable def avgSq (χ : (I → ℝ) → ℝ) (b : ℝ)
    (f : Mid I M → ℂ) (l : ℕ) (y : Mid I M) : ℝ≥0∞ :=
  ∫⁻ X in closedBall (0 : MatX I M) (b + 1),
    ‖planeAvg χ ((2 : ℝ)⁻¹ ^ l) X f y‖ₑ ^ 2

private lemma avgSq_measurable {χ : (I → ℝ) → ℝ} (hχ : IsBump χ)
    (b : ℝ) {f : Mid I M → ℂ} (hf : Continuous f) (l : ℕ) :
    Measurable (avgSq χ b f l) ∧
    (∫⁻ y, avgSq χ b f l y) =
      ∫⁻ X in closedBall (0 : MatX I M) (b + 1),
        ∫⁻ y, ‖planeAvg χ ((2 : ℝ)⁻¹ ^ l) X f y‖ₑ ^ 2 := by
  have hm : Measurable (fun p : Mid I M × MatX I M ↦
      ‖planeAvg χ ((2 : ℝ)⁻¹ ^ l) p.2 f p.1‖ₑ ^ 2) := by
    have ha : Measurable (fun p : Mid I M × MatX I M ↦
        planeAvg χ ((2 : ℝ)⁻¹ ^ l) p.2 f p.1) :=
      measurable_planeAvg hχ _ measurable_snd measurable_fst
        (hf.measurable.comp measurable_snd)
    fun_prop
  constructor
  · exact hm.lintegral_prod_right
  · unfold avgSq
    apply lintegral_lintegral_swap
    exact hm.aemeasurable

private noncomputable def badWeight (B N C θ k : ℝ) (i l : ℕ) : ℝ :=
  B * N * (max 1 (C * 2 ^ i * ((2 : ℝ)⁻¹ ^ l) / decay k i)) ^ θ *
    decay k i ^ (-(2 : ℝ))

private lemma weighted_avg_bound {χ : (I → ℝ) → ℝ} (hχ : IsBump χ)
    {b B N C P θ k β : ℝ} (hB : 0 < B) (hN : 0 ≤ N)
    (hC : 0 < C) (hP : 0 < P) (hθ : 0 ≤ θ) (hj : θ ≤ dm I)
    (hk : 0 < k) (hkβ : (θ + 5) * k ≤ β)
    (i l : ℕ) (hl : l ≤ 2 * i) {f : Mid I M → ℂ} (hf : Continuous f)
    {E : ℝ≥0∞}
    (ha : (∫⁻ X in closedBall (0 : MatX I M) (b + 1),
      ∫⁻ y, ‖planeAvg χ ((2 : ℝ)⁻¹ ^ l) X f y‖ₑ ^ 2) ≤
        ENNReal.ofReal (P * min 1 ((2 : ℝ) ^ (((l : ℝ) - i) * dm I))) *
          (ENNReal.ofReal (C * decay β i) * E)) :
    (∫⁻ y, ENNReal.ofReal (badWeight B N C θ k i l) * avgSq χ b f l y) ≤
      ENNReal.ofReal (decay k i) * (ENNReal.ofReal (decay k l) *
        (ENNReal.ofReal (B * N * P * C * (max 1 C) ^ θ) * E)) := by
  obtain ⟨hm, heq⟩ := avgSq_measurable hχ b hf l
  rw [lintegral_const_mul _ hm, heq]
  apply le_trans (mul_le_mul_right ha _)
  have hp := decay_pos k i
  have hp' := decay_pos k l
  have hβ' := decay_pos β i
  have hw : 0 ≤ badWeight B N C θ k i l := by
    unfold badWeight
    positivity
  have hmin : 0 ≤ min 1 ((2 : ℝ) ^ (((l : ℝ) - i) * dm I)) := by positivity
  simp only [← mul_assoc]
  rw [← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left ?_ E
  apply ENNReal.ofReal_le_ofReal
  have hd := dyadic_factor hC hθ hj hk hkβ i l hl
  unfold badWeight
  calc
    _ = (B * N * P * C) *
        ((max 1 (C * 2 ^ i * ((2 : ℝ)⁻¹ ^ l) / decay k i)) ^ θ *
          decay k i ^ (-(2 : ℝ)) *
            min 1 ((2 : ℝ) ^ (((l : ℝ) - i) * dm I)) * decay β i) := by ring
    _ ≤ (B * N * P * C) * ((max 1 C) ^ θ * (decay k i * decay k l)) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

private lemma matrix_bc {χ : (I → ℝ) → ℝ} (hχ : IsBump χ)
    {b θ C k β : ℝ} (hb : 0 < b) (hθ : 0 ≤ θ) (hj : θ < dm I)
    (hC : 0 < C) (hk : 0 < k) (hkβ : (θ + 5) * k ≤ β)
    (f : ℕ → Mid I M → ℂ) (hc : ∀ i, Continuous (f i))
    (hlip : ∀ i y y', ‖f i y - f i y'‖ ≤ C * 2 ^ i * ‖y - y'‖)
    {E : ℝ≥0∞} (hE : E ≠ ∞)
    (hfreq : ∃ c : ℝ, 0 < c ∧ ∀ i : ℕ, ∃ u : Mid I M → ℂ,
      MemLp u 2 volume ∧ Integrable u ∧
      (∀ y, f i y =
        ∫ ξ, u ξ * Complex.exp (((2 * Real.pi * ∑ j, y j * ξ j : ℝ) : ℂ) * Complex.I)) ∧
      (∀ ξ, ‖ξ‖ < c * 2 ^ i → u ξ = 0) ∧
      ∫⁻ ξ, ‖u ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (C * decay β i) * E)
    (N : ℝ) (hN : 0 ≤ N) :
    ∀ᵐ y : Mid I M, ∀ ν : Measure (MatX I M), IsFiniteMeasure ν →
      ν (closedBall 0 b)ᶜ = 0 → Growth ν (dm M * dm I - θ) N →
      ∀ᵐ X ∂ν, ∀ᶠ i in atTop, ∀ l : ℕ, l ≤ 2 * i →
        ‖planeAvg χ ((2 : ℝ)⁻¹ ^ l) X (f i) y‖ ≤ decay k i := by
  obtain ⟨c, hc0, hu⟩ := hfreq
  obtain ⟨P, hP, havg⟩ := planeAvg_sq_le (I := I) (M := M)
    (b + 1) c (by linarith) hc0 hχ
  obtain ⟨B, hB, hbad⟩ := bad_le (I := I) (M := M) b θ hb hθ hχ
  let F (i l : ℕ) (y : Mid I M) :=
    ENNReal.ofReal (badWeight B N C θ k i l) * avgSq χ b (f i) l y
  have hm : ∀ i l, Measurable (F i l) := by
    intro i l
    exact measurable_const.mul (avgSq_measurable hχ b (hc i) l).1
  have hF : ∀ i l : ℕ, l ≤ 2 * i →
      (∫⁻ y, F i l y) ≤ ENNReal.ofReal (decay k i) *
        (ENNReal.ofReal (decay k l) *
          (ENNReal.ofReal (B * N * P * C * (max 1 C) ^ θ) * E)) := by
    intro i l hl
    obtain ⟨u, hu₂, hu₁, hrep, hzero, hnorm⟩ := hu i
    apply weighted_avg_bound hχ hB hN hC hP hθ hj.le hk hkβ i l hl (hc i)
    exact (havg i u (f i) hu₂ hu₁ hrep hzero l).trans (mul_le_mul_right hnorm _)
  filter_upwards [ae_grid_sum volume F hm hk
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE) hF] with y hy
  intro ν hν hbox hgr
  let S (i l : ℕ) := {X : MatX I M |
    decay k i < ‖planeAvg χ ((2 : ℝ)⁻¹ ^ l) X (f i) y‖}
  let T (i : ℕ) := ⋃ l ∈ Finset.range (2 * i + 1), S i l
  have hS : ∀ i l, ν (S i l) ≤ F i l y := by
    intro i l
    exact hbad N ν hN hν hbox hgr (f i) (C * 2 ^ i) (decay k i)
      ((2 : ℝ)⁻¹ ^ l) (hc i) (by positivity) (hlip i) (decay_pos k i)
      (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) y
  have hT : (∑' i, ν (T i)) ≠ ∞ := by
    apply ne_top_of_le_ne_top hy
    apply ENNReal.tsum_le_tsum
    intro i
    apply le_trans (measure_biUnion_finset_le _ _)
    exact Finset.sum_le_sum fun l _ ↦ hS i l
  filter_upwards [ae_eventually_notMem hT] with X hX
  filter_upwards [hX] with i hi
  intro l hl
  apply le_of_not_gt
  intro hn
  exact hi (mem_iUnion.mpr ⟨l, mem_iUnion.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl), hn⟩⟩)

private lemma good_ae {χ : (I → ℝ) → ℝ} (hχ : IsBump χ)
    {b θ C k β : ℝ} (hb : 0 < b) (hθ : 0 ≤ θ) (hj : θ < dm I)
    (hC : 0 < C) (hk : 0 < k) (hk1 : k ≤ 1) (hkβ : (θ + 5) * k ≤ β)
    (Ψ : Mid I M → ℂ) (h : Mid I M → ℝ) (hm : Measurable h)
    (hc : ∀ i, Continuous (mol Ψ i h))
    (hlip : ∀ i y y', ‖piece Ψ h i y - piece Ψ h i y'‖ ≤ C * 2 ^ i * ‖y - y'‖)
    {E : ℝ≥0∞} (hE : E ≠ ∞)
    (he : ∀ i, ∫⁻ y, ‖mol Ψ i h y - (h y : ℂ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (C * decay β i) * E)
    (hfreq : ∃ c : ℝ, 0 < c ∧ ∀ i : ℕ, ∃ u : Mid I M → ℂ,
      MemLp u 2 volume ∧ Integrable u ∧
      (∀ y, piece Ψ h i y =
        ∫ ξ, u ξ * Complex.exp (((2 * Real.pi * ∑ j, y j * ξ j : ℝ) : ℂ) * Complex.I)) ∧
      (∀ ξ, ‖ξ‖ < c * 2 ^ i → u ξ = 0) ∧
      ∫⁻ ξ, ‖u ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (C * decay β i) * E)
    (N : ℝ) (hN : 0 ≤ N) :
    ∀ᵐ y : Mid I M, h y ≠ 0 → ∀ ν : Measure (MatX I M), IsFiniteMeasure ν →
      ν (closedBall 0 b)ᶜ = 0 → Growth ν (dm M * dm I - θ) N →
      ∀ᵐ X ∂ν, Good χ Ψ k h y X := by
  have hkβ' : 3 * k ≤ β := by nlinarith [mul_nonneg hθ hk.le]
  have hpc : ∀ i, Continuous (piece Ψ h i) :=
    fun i ↦ (hc (i + 1)).sub (hc i)
  filter_upwards [ae_mol_error Ψ h hm hc hC hk hkβ' hE he,
    matrix_bc hχ hb hθ hj hC hk hkβ (piece Ψ h) hpc hlip hE hfreq N hN]
    with y hy hmat
  intro hn ν hν hbox hgr
  filter_upwards [hmat ν hν hbox hgr] with X hX
  exact small_scales hχ hk hk1 hC hlip y X hy hX hn

private noncomputable def fourierEnergy (β : ℝ) (g : (ι → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ξ, ‖ft (volume.withDensity g) ξ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ξ‖) ^ β)

private lemma measurable_ft_withDensity_min {S : Type*} [MeasurableSpace S]
    {g : S × (ι → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun p : S × (ι → ℝ) ↦
      ft (volume.withDensity fun w ↦ min (g (p.1, w)) 1) p.2) := by
  let F (p : (S × (ι → ℝ)) × (ι → ℝ)) :=
    (min (g (p.1.1, p.2)) 1).toReal •
      Complex.exp (((-(2 * Real.pi * ∑ i, p.2 i * p.1.2 i) : ℝ) : ℂ) * Complex.I)
  have hF : Measurable F := by
    unfold F
    fun_prop
  have hI : Measurable (fun p : S × (ι → ℝ) ↦ ∫ x : ι → ℝ, F (p, x)) :=
    hF.stronglyMeasurable.integral_prod_right'.measurable
  convert hI using 1
  funext p
  unfold ft
  have hm : Measurable (fun w ↦ min (g (p.1, w)) 1) := by fun_prop
  have hfin : ∀ᵐ w, min (g (p.1, w)) 1 < ∞ :=
    Eventually.of_forall fun _ ↦ lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hm hfin] <;> rfl

private lemma measurable_fourierEnergy {S : Type*} [MeasurableSpace S]
    {g : S × (ι → ℝ) → ℝ≥0∞} (hg : Measurable g) (β : ℝ) :
    Measurable (fun s ↦ fourierEnergy β (fun w ↦ min (g (s, w)) 1)) := by
  have hf := measurable_ft_withDensity_min hg
  have hm : Measurable (fun p : S × (ι → ℝ) ↦
      ‖ft (volume.withDensity fun w ↦ min (g (p.1, w)) 1) p.2‖ₑ ^ 2 *
        ENNReal.ofReal ((1 + ‖p.2‖) ^ β)) := by
    fun_prop
  exact hm.lintegral_prod_right

private lemma density_support {K : Set (Pt I L M)} (hK : IsCompact K)
    {ρ : Measure (Pt I L M)} (hρK : ρ Kᶜ = 0)
    (D : MatD I L M) {g : Mid I M → ℝ≥0∞} (hg : Measurable g)
    (hd : ρ.map (TD D) = volume.withDensity g) :
    ∀ᵐ y, g y ≠ 0 → y ∈ TD D '' K := by
  apply (ae_withDensity_iff hg).mp
  rw [← hd, ae_iff]
  change ρ.map (TD D) (TD D '' K)ᶜ = 0
  rw [Measure.map_apply (continuous_TD D).measurable
    (hK.image (continuous_TD D)).measurableSet.compl]
  apply measure_mono_null _ hρK
  intro x hx hxK
  exact hx ⟨x, hxK, rfl⟩

private lemma density_clip {K : Set (Pt I L M)} (hK : IsCompact K)
    {ρ : Measure (Pt I L M)} (hρK : ρ Kᶜ = 0)
    (D : MatD I L M) {g : Mid I M → ℝ≥0∞} (hg : Measurable g)
    (hd : ρ.map (TD D) = volume.withDensity g)
    (h : Mid I M → ℝ)
    (hin : ∀ y, y ∈ TD D '' K → h y = (min (g y) 1).toReal)
    (hout : ∀ y, y ∉ TD D '' K → h y = 0) :
    (volume.withDensity fun y ↦ ENNReal.ofReal (h y)) =
      volume.withDensity (fun y ↦ min (g y) 1) ∧
    ∀ᵐ x ∂ρ, h (TD D x) ≠ 0 := by
  have hs := density_support hK hρK D hg hd
  constructor
  · apply withDensity_congr_ae
    filter_upwards [hs] with y hy
    by_cases hym : y ∈ TD D '' K
    · rw [hin y hym, ENNReal.ofReal_toReal]
      exact ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    · have hz : g y = 0 := by
        by_contra hn
        exact hym (hy hn)
      simp [hout y hym, hz]
  · suffices hp : ∀ᵐ y ∂ρ.map (TD D), h y ≠ 0 from
      ae_of_ae_map (continuous_TD D).measurable.aemeasurable hp
    rw [hd]
    apply (ae_withDensity_iff hg).mpr
    filter_upwards [hs] with y hy
    intro hn
    rw [hin y (hy hn)]
    exact (ENNReal.toReal_pos_iff.mpr
      ⟨lt_min (pos_iff_ne_zero.mpr hn) zero_lt_one,
        lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top⟩).ne'

private lemma compact_clip {K : Set (Pt I L M)} (hK : IsCompact K)
    (r : ℝ) {g : MatD I L M × Mid I M → ℝ≥0∞} (hg : Measurable g) :
    ∃ (h : MatD I L M × Mid I M → ℝ) (R : ℝ), Measurable h ∧
      (∀ D y, 0 ≤ h (D, y)) ∧ (∀ D y, h (D, y) ≤ 1) ∧
      (∀ D y, y ∉ closedBall 0 R → h (D, y) = 0) ∧
      (∀ D y, y ∉ TD D '' K → h (D, y) = 0) ∧
      (∀ D ∈ closedBall 0 r, ∀ y ∈ TD D '' K,
        h (D, y) = (min (g (D, y)) 1).toReal) := by
  let F : Set (MatD I L M × Mid I M) :=
    (fun p : MatD I L M × Pt I L M ↦ (p.1, TD p.1 p.2)) ''
      (closedBall 0 r ×ˢ K)
  have hF : IsCompact F :=
    ((isCompact_closedBall _ _).prod hK).image
      (continuous_fst.prodMk continuous_TD₂)
  obtain ⟨R, hR⟩ := (hF.image continuous_snd).isBounded.subset_closedBall 0
  let h := F.indicator (fun p ↦ (min (g p) 1).toReal)
  have hmem (D : MatD I L M) (y : Mid I M) (hp : (D, y) ∈ F) :
      y ∈ TD D '' K := by
    obtain ⟨⟨D', x⟩, ⟨_, hx⟩, he⟩ := hp
    simp only [Prod.mk.injEq] at he
    rw [← he.1]
    exact ⟨x, hx, he.2⟩
  refine ⟨h, R, Measurable.indicator (by fun_prop) hF.measurableSet, ?_, ?_, ?_, ?_, ?_⟩
  · intro D y
    exact indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _
  · intro D y
    by_cases hp : (D, y) ∈ F
    · rw [show h (D, y) = (min (g (D, y)) 1).toReal from indicator_of_mem hp _]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top
        (min_le_right (g (D, y)) 1)
    · simp [h, hp]
  · intro D y hy
    apply indicator_of_notMem
    intro hp
    exact hy (hR ⟨(D, y), hp, rfl⟩)
  · intro D y hy
    exact indicator_of_notMem (fun hp ↦ hy (hmem D y hp)) _
  · intro D hD y hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hp : (D, TD D x) ∈ F := ⟨(D, x), ⟨hD, hx⟩, rfl⟩
    exact indicator_of_mem hp _

set_option maxHeartbeats 1200000 in
private lemma exists_good_set (b r θ s Cρ : ℝ) (hb : 0 < b) (hr : 0 < r)
    (hCρ : 0 ≤ Cρ) (hθ : 0 ≤ θ) (hj : θ < dm I)
    (hsp : dm I + dm M < s) {K : Set (Pt I L M)} (hK : IsCompact K)
    (ρ : Measure (Pt I L M)) [IsFiniteMeasure ρ] (hρK : ρ Kᶜ = 0)
    (hρ : Growth ρ s Cρ) :
    ∃ H : Set ((Pt I L M × MatD I L M) × MatX I M), MeasurableSet H ∧
      (∀ x D X, x ∈ nullPts (dm I) K (glue X D) → ((x, D), X) ∉ H) ∧
      ∀ N : ℕ, ∀ᵐ D ∂(volume.restrict (closedBall (0 : MatD I L M) r)),
        ∀ᵐ x ∂ρ, ∀ ν : Measure (MatX I M), IsFiniteMeasure ν →
          ν (closedBall 0 b)ᶜ = 0 → Growth ν (dm M * dm I - θ) N →
          ∀ᵐ X ∂ν, ((x, D), X) ∈ H := by
  let β := min 1 ((s - (dm I + dm M)) / 2)
  have hβ : 0 < β := lt_min zero_lt_one (by linarith)
  have hβs : β < s - (dm I + dm M) :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hβ2 : β < 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let k := β / (θ + 5)
  have hk : 0 < k := div_pos hβ (by linarith)
  have hkβ : (θ + 5) * k ≤ β := by
    unfold k
    rw [mul_div_cancel₀ _ (by linarith : θ + 5 ≠ 0)]
  have hk1 : k ≤ 1 := by
    unfold k
    apply (div_le_iff₀ (by linarith : 0 < θ + 5)).mpr
    linarith
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  have hρR : ρ (closedBall 0 R₀)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hR₀) hρK
  obtain ⟨C', _, hcap⟩ := cap (I := I) (L := L) (M := M)
    r R₀ s β Cρ hr hCρ hsp hβ hβs hβ2
  obtain ⟨g, hg, hd, _, he⟩ := hcap ρ inferInstance hρR hρ
  have hfin : ∀ᵐ D ∂(volume.restrict (closedBall (0 : MatD I L M) r)),
      fourierEnergy β (fun w ↦ min (g (D, w)) 1) ≠ ∞ :=
    finite_ae (measurable_fourierEnergy hg β)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (he 1))
  obtain ⟨h, R, hm, h0, h1, hR, hout, hin⟩ := compact_clip hK r hg
  obtain ⟨Ψ, hΨ, _, C, hC, hmol⟩ :=
    exists_mollifier (ι := I ⊕ M) β R hβ
  obtain ⟨χ, hχ⟩ := exists_bump (I := I)
  let H : Set ((Pt I L M × MatD I L M) × MatX I M) :=
    {p | Good χ Ψ k (fun w ↦ h (p.1.2, w)) (TD p.1.2 p.1.1) p.2}
  have hH : MeasurableSet H := by
    apply measurableSet_good hχ hΨ k hm
      (measurable_snd.comp measurable_fst) _ measurable_snd
    exact continuous_TD₂.measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_fst))
  have hmD (D : MatD I L M) : Measurable (fun w ↦ h (D, w)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  refine ⟨H, hH, ?_, ?_⟩
  · intro x D X hx
    obtain ⟨hc, hbd, _, hoff, _, _⟩ :=
      hmol _ (hmD D) (h0 D) (h1 D) (hR D)
    exact good_not_null hK hχ hk D _ hc hbd
      (hoff _ (hK.image (continuous_TD D)).isClosed (hout D)) x X hx
  · intro N
    filter_upwards [hd, hfin, ae_restrict_mem measurableSet_closedBall]
      with D hdD hED hD
    have hgD : Measurable (fun w ↦ g (D, w)) :=
      hg.comp (measurable_const.prodMk measurable_id)
    obtain ⟨hden, hpos⟩ := density_clip hK hρK D hgD hdD
      (fun y ↦ h (D, y)) (hin D hD) (hout D)
    have hED' : fourierEnergy β (fun w ↦ ENNReal.ofReal (h (D, w))) ≠ ∞ := by
      unfold fourierEnergy at hED ⊢
      rw [hden]
      exact hED
    obtain ⟨hc, _, hlip, _, herr, hfreq⟩ :=
      hmol _ (hmD D) (h0 D) (h1 D) (hR D)
    have ha := good_ae hχ hb hθ hj hC hk hk1 hkβ Ψ _ (hmD D) hc hlip
      hED' herr hfreq (N : ℝ) (by positivity)
    have ham : ∀ᵐ y ∂ρ.map (TD D), h (D, y) ≠ 0 →
        ∀ ν : Measure (MatX I M), IsFiniteMeasure ν →
          ν (closedBall 0 b)ᶜ = 0 → Growth ν (dm M * dm I - θ) N →
          ∀ᵐ X ∂ν, Good χ Ψ k (fun w ↦ h (D, w)) y X := by
      rw [hdD]
      exact (withDensity_absolutelyContinuous _ _).ae_le ha
    filter_upwards [hpos, ae_of_ae_map (continuous_TD D).measurable.aemeasurable ham]
      with x hx hx'
    exact hx' hx

private lemma lintegral_eq_zero_of_ae_zero {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {f : S → ℝ≥0∞} (h : ∀ᵐ x ∂μ, f x = 0) :
    (∫⁻ x, f x ∂μ) = 0 := by
  calc
    _ = ∫⁻ _x, (0 : ℝ≥0∞) ∂μ := lintegral_congr_ae h
    _ = 0 := by simp

private lemma flip_kernel_ae {S T U : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSpace U] (μ : Measure S) (ν : Measure T) [SFinite μ] [SFinite ν]
    (κD : Kernel (S × T) U) [IsSFiniteKernel κD]
    {H : Set ((S × T) × U)} (hH : MeasurableSet H)
    (h : ∀ᵐ t ∂ν, ∀ᵐ s ∂μ, ∀ᵐ u ∂κD (s, t), ((s, t), u) ∈ H) :
    ∀ᵐ s ∂μ, ∀ᵐ t ∂ν, ∀ᵐ u ∂κD (s, t), ((s, t), u) ∈ H := by
  let f := Hᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞))
  let F (p : S × T) := ∫⁻ u, f (p, u) ∂κD p
  have hf : Measurable f := measurable_const.indicator hH.compl
  have hF : Measurable F := by
    unfold F
    first
    | exact hf.lintegral_kernel_prod_right'
    | exact hf.lintegral_kernel_prod_right' κD
  have he (p : S × T) : F p = 0 ↔ ∀ᵐ u ∂κD p, (p, u) ∈ H := by
    have hfp : Measurable (fun u ↦ f (p, u)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    have hchar (u : U) : f (p, u) = 0 ↔ (p, u) ∈ H := by
      by_cases hu : (p, u) ∈ H <;> simp [f, hu]
    unfold F
    rw [lintegral_eq_zero_iff hfp]
    simp only [Filter.EventuallyEq, Pi.zero_apply, hchar]
  have hz : (∫⁻ s, ∫⁻ t, F (s, t) ∂ν ∂μ) = 0 := by
    rw [lintegral_lintegral_swap (f := fun s t ↦ F (s, t)) hF.aemeasurable]
    apply lintegral_eq_zero_of_ae_zero
    filter_upwards [h] with t ht
    apply lintegral_eq_zero_of_ae_zero
    filter_upwards [ht] with s hs
    exact (he (s, t)).mpr hs
  have hm : Measurable (fun s ↦ ∫⁻ t, F (s, t) ∂ν) :=
    hF.lintegral_prod_right'
  filter_upwards [(lintegral_eq_zero_iff hm).mp hz] with s hs
  have hs' : (∫⁻ t, F (s, t) ∂ν) = 0 := hs
  have hms : Measurable (fun t ↦ F (s, t)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  filter_upwards [(lintegral_eq_zero_iff hms).mp hs'] with t ht
  exact (he (s, t)).mp ht

private lemma restrict_growth {S : Type*} [MeasurableSpace S]
    (b θ : ℝ) (N : ℕ) (κD : Kernel S (MatX I M))
    (G : Set (S × MatX I M)) (p : S)
    (hbox : κD p (closedBall 0 b)ᶜ = 0)
    (hgr : ∀ X u, 0 < u → u ≤ 1 →
      κD p ({X' | (p, X') ∈ G} ∩ closedBall X u) ≤
        ENNReal.ofReal (N * u ^ (dm M * dm I - θ))) :
    let ν := (κD p).restrict {X | (p, X) ∈ G}
    IsFiniteMeasure ν ∧ ν (closedBall 0 b)ᶜ = 0 ∧
      Growth ν (dm M * dm I - θ) N := by
  let ν := (κD p).restrict {X | (p, X) ∈ G}
  have hb : ν (closedBall 0 b)ᶜ = 0 := by
    unfold ν
    rw [Measure.restrict_apply measurableSet_closedBall.compl]
    exact measure_mono_null inter_subset_left hbox
  have hg : Growth ν (dm M * dm I - θ) N := by
    intro X u hu hu'
    unfold ν
    rw [Measure.restrict_apply measurableSet_closedBall, inter_comm]
    exact hgr X u hu hu'
  obtain ⟨C, _, hC⟩ := mass_le_mat (M := M) (κ := I) b N (dm M * dm I - θ)
  have hfin : IsFiniteMeasure ν :=
    ⟨lt_of_le_of_lt (hC ν hb hg) ENNReal.ofReal_lt_top⟩
  exact ⟨hfin, hb, hg⟩

private lemma all_slices_good {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsFiniteMeasure μ] (b b' r θ : ℝ) (hr : b' ≤ r)
    (κD : Kernel (S × MatD I L M) (MatX I M)) [IsSFiniteKernel κD]
    (G : ℕ → Set ((S × MatD I L M) × MatX I M))
    (hG : ∀ N, MeasurableSet (G N))
    (hbox : ∀ p, κD p (closedBall 0 b)ᶜ = 0)
    (hDbox : ∀ p, p.2 ∉ closedBall 0 b' → κD p = 0)
    (hcover : ∀ᵐ x ∂μ, ∀ᵐ D, κD (x, D) {X | ∀ N, ((x, D), X) ∉ G N} = 0)
    (hgr : ∀ N p X u, 0 < u → u ≤ 1 →
      κD p ({X' | (p, X') ∈ G N} ∩ closedBall X u) ≤
        ENNReal.ofReal (N * u ^ (dm M * dm I - θ)))
    (H : Set ((S × MatD I L M) × MatX I M)) (hH : MeasurableSet H)
    (ha : ∀ N : ℕ, ∀ᵐ D ∂(volume.restrict (closedBall (0 : MatD I L M) r)),
      ∀ᵐ x ∂μ, ∀ ν : Measure (MatX I M), IsFiniteMeasure ν →
        ν (closedBall 0 b)ᶜ = 0 → Growth ν (dm M * dm I - θ) N →
        ∀ᵐ X ∂ν, ((x, D), X) ∈ H) :
    ∀ᵐ x ∂μ, ∀ᵐ D, ∀ᵐ X ∂κD (x, D), ((x, D), X) ∈ H := by
  have hN (N : ℕ) : ∀ᵐ x ∂μ, ∀ᵐ D, ∀ᵐ X ∂κD (x, D),
      ((x, D), X) ∈ (G N)ᶜ ∪ H := by
    apply flip_kernel_ae μ volume κD ((hG N).compl.union hH)
    have ha' := (ae_restrict_iff' measurableSet_closedBall).mp (ha N)
    filter_upwards [ha'] with D hD
    by_cases hd : D ∈ closedBall 0 r
    · filter_upwards [hD hd] with x hx
      let p := (x, D)
      let T := {X | (p, X) ∈ G N}
      have hT : MeasurableSet T :=
        (hG N).preimage (measurable_const.prodMk measurable_id)
      obtain ⟨hfin, hb, hg⟩ :=
        restrict_growth b θ N κD (G N) p (hbox p) (hgr N p)
      have hh := (ae_restrict_iff' hT).mp
        (hx ((κD p).restrict T) hfin hb hg)
      filter_upwards [hh] with X hX
      exact or_iff_not_imp_left.mpr fun hn ↦ hX (not_not.mp hn)
    · apply Eventually.of_forall
      intro x
      have hd' : D ∉ closedBall 0 b' :=
        fun h ↦ hd (closedBall_subset_closedBall hr h)
      rw [hDbox (x, D) hd']
      simp
  filter_upwards [hcover, ae_all_iff.mpr hN] with x hx hx'
  filter_upwards [hx, ae_all_iff.mpr hx'] with D hD hD'
  have hmem : ∀ᵐ X ∂κD (x, D), ∃ N, ((x, D), X) ∈ G N := by
    rw [ae_iff]
    simpa only [not_exists] using hD
  filter_upwards [hmem, ae_all_iff.mpr hD'] with X hX hX'
  obtain ⟨N, hN'⟩ := hX
  exact (hX' N).resolve_left (not_not.mpr hN')

private lemma slice_conclusion {K : Set (Pt I L M)}
    (ρ : Measure (Pt I L M))
    (ω : Kernel (Pt I L M) (M → I ⊕ L → ℝ))
    (κD : Kernel (Pt I L M × MatD I L M) (MatX I M))
    (hid : ∀ f : Pt I L M × (M → I ⊕ L → ℝ) × (I → L → ℝ) → ℝ≥0∞, Measurable f →
      ∫⁻ x, ∫⁻ A, (∫⁻ Q in closedBall 0 1, f (x, A, Q)) ∂(ω x) ∂ρ =
        ∫⁻ x, (∫⁻ D, ∫⁻ X, f (x, glue X D, fun i ↦ D (Sum.inl i)) ∂(κD (x, D))) ∂ρ)
    (hnull : ∀ᵐ x ∂ρ, ∀ᵐ A ∂ω x, x ∈ nullPts (dm I) K A)
    (H : Set ((Pt I L M × MatD I L M) × MatX I M)) (hH : MeasurableSet H)
    (hn : ∀ x D X, x ∈ nullPts (dm I) K (glue X D) → ((x, D), X) ∉ H)
    (ha : ∀ᵐ x ∂ρ, ∀ᵐ D, ∀ᵐ X ∂κD (x, D), ((x, D), X) ∈ H) :
    ∀ᵐ x ∂ρ, ω x = 0 := by
  let T (p : Pt I L M × (M → I ⊕ L → ℝ) × (I → L → ℝ)) :=
    ((p.1, toD p.2.1 p.2.2), fstC p.2.1)
  have hT : Measurable T :=
    (measurable_fst.prodMk (continuous_toD.measurable.comp measurable_snd)).prodMk
      (continuous_fstC.measurable.comp (measurable_fst.comp measurable_snd))
  let f := (T ⁻¹' Hᶜ).indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator (hH.compl.preimage hT)
  have hz : (∫⁻ x, ∫⁻ A, (∫⁻ Q in closedBall 0 1, f (x, A, Q)) ∂(ω x) ∂ρ) = 0 := by
    rw [hid f hf]
    apply lintegral_eq_zero_of_ae_zero
    filter_upwards [ha] with x hx
    apply lintegral_eq_zero_of_ae_zero
    filter_upwards [hx] with D hD
    apply lintegral_eq_zero_of_ae_zero
    filter_upwards [hD] with X hX
    simp [f, T, toD_glue, fstC_glue, hX]
  let V := volume (closedBall (0 : I → L → ℝ) 1)
  have hV : V ≠ 0 := by
    have hp : 0 < volume (ball (0 : I → L → ℝ) 1) :=
      measure_ball_pos volume _ (by norm_num)
    exact (lt_of_lt_of_le hp (measure_mono ball_subset_closedBall)).ne'
  have hz' : (∫⁻ x, V * ω x univ ∂ρ) = 0 := by
    refine Eq.trans (lintegral_congr_ae ?_) hz
    filter_upwards [hnull] with x hx
    calc
      _ = ∫⁻ _A, V ∂ω x := by rw [lintegral_const]
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [hx] with A hA
        have h1 : ∀ Q : I → L → ℝ, f (x, A, Q) = 1 := by
          intro Q
          apply indicator_of_mem
          change ((x, toD A Q), fstC A) ∉ H
          apply hn
          rw [glue_toD]
          exact hA
        simp only [h1, lintegral_const, one_mul, Measure.restrict_apply_univ, V]
  have hm : Measurable (fun x ↦ V * ω x univ) :=
    measurable_const.mul (Kernel.measurable_coe ω MeasurableSet.univ)
  filter_upwards [(lintegral_eq_zero_iff hm).mp hz'] with x hx
  have hx' : V * ω x univ = 0 := hx
  exact Measure.measure_univ_eq_zero.mp ((mul_eq_zero.mp hx').resolve_left hV)

set_option maxHeartbeats 1200000 in
theorem point_core (b C θ s Cρ : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (hCρ : 0 ≤ Cρ) (h0 : 0 ≤ θ)
    (h2 : θ < dm I) (hsp : dm I + dm M < s) {K : Set ((I ⊕ L) ⊕ M → ℝ)} (hK : IsCompact K)
    (ρ : Measure ((I ⊕ L) ⊕ M → ℝ)) [IsFiniteMeasure ρ] (hρK : ρ Kᶜ = 0) (hρ : Growth ρ s Cρ)
    (ω : Kernel ((I ⊕ L) ⊕ M → ℝ) (M → I ⊕ L → ℝ)) (hbox : ∀ x, ω x (closedBall 0 b)ᶜ = 0)
    (hgr : ∀ x, Growth (ω x) (dm M * dm (I ⊕ L) - θ) C)
    (hnull : ∀ᵐ x ∂ρ, ∀ᵐ A ∂ω x, x ∈ nullPts (dm I) K A) : ∀ᵐ x ∂ρ, ω x = 0 := by
  obtain ⟨θ₁, hθ₁, hθ₂⟩ := exists_between h2
  obtain ⟨ωD, G, b', hsf, hG, _, hboxD, hDbox, hid, hcover, hgrowth⟩ :=
    slice b C θ θ₁ hb hC h0 hθ₁ hθ₂ ρ ω hbox hgr
  letI : IsSFiniteKernel ωD := hsf
  let r := max 1 b'
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨H, hH, hn, ha⟩ :=
    exists_good_set b r θ₁ s Cρ hb hr hCρ (h0.trans hθ₁.le) hθ₂ hsp hK ρ hρK hρ
  have hall := all_slices_good ρ b b' r θ₁ (le_max_right _ _) ωD G hG
    hboxD hDbox hcover hgrowth H hH ha
  exact slice_conclusion ρ ω ωD hid hnull H hH hn hall

end NullSec
