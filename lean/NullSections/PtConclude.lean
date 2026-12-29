-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.PtMollify

/-!
# The conclusion at one point

If all averages of the pieces are small, the function vanishes at a point with a null section.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

private theorem continuous_up (X : M → I → ℝ) : Continuous (up X) := by
  refine continuous_pi fun i ↦ ?_
  cases i <;> simp only [up, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

private theorem integrable_avg {χ : (I → ℝ) → ℝ} (hχ : IsBump χ) (X : M → I → ℝ)
    {f : (I ⊕ M → ℝ) → ℂ} (hf : Continuous f) (y : I ⊕ M → ℝ) (a : ℝ) :
    Integrable fun v ↦ (χ v : ℂ) * f (y + up X (a • v)) := by
  have hc : Continuous fun v ↦ (χ v : ℂ) * f (y + up X (a • v)) :=
    (Complex.continuous_ofReal.comp hχ.1.continuous).mul
      (hf.comp (continuous_const.add ((continuous_up X).comp (continuous_const_smul a))))
  refine hc.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0 : I → ℝ) 1) fun v hv ↦ ?_
  rw [hχ.2.2.1 v hv]
  simp

private theorem avg_sub {χ : (I → ℝ) → ℝ} (hχ : IsBump χ) (X : M → I → ℝ)
    {f g : (I ⊕ M → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g) (y : I ⊕ M → ℝ) (a : ℝ) :
    planeAvg χ a X (fun w ↦ f w - g w) y = planeAvg χ a X f y - planeAvg χ a X g y := by
  unfold planeAvg
  rw [← integral_sub (integrable_avg hχ X hf y a) (integrable_avg hχ X hg y a)]
  exact integral_congr_ae (ae_of_all _ fun v ↦ by ring)

private theorem integrable_bump {χ : (I → ℝ) → ℝ} (hχ : IsBump χ) : Integrable χ :=
  hχ.1.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : I → ℝ) 1) fun v hv ↦ hχ.2.2.1 v hv)

/-- The average tends to zero when the functions tend to zero off a set with null section. -/
private theorem avg_tendsto_zero {χ : (I → ℝ) → ℝ} (hχ : IsBump χ) (X : M → I → ℝ)
    (F : ℕ → (I ⊕ M → ℝ) → ℂ) (hF : ∀ n, Continuous (F n)) (C : ℝ) (hC : ∀ n y, ‖F n y‖ ≤ C)
    (S : Set (I ⊕ M → ℝ)) (hS : ∀ y, y ∉ S → Tendsto (fun n ↦ F n y) atTop (𝓝 0))
    (y : I ⊕ M → ℝ) (hy : volume {v : I → ℝ | y + up X v ∈ S} = 0) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n ↦ planeAvg χ a X (F n) y) atTop (𝓝 0) := by
  have hae : ∀ᵐ v : I → ℝ, y + up X (a • v) ∉ S := by
    have h1 := Measure.addHaar_preimage_smul (volume : Measure (I → ℝ)) ha.ne'
      {v : I → ℝ | y + up X v ∈ S}
    rw [hy, mul_zero] at h1
    rw [ae_iff]
    simpa using h1
  have h2 := tendsto_integral_of_dominated_convergence (μ := (volume : Measure (I → ℝ)))
    (F := fun n v ↦ (χ v : ℂ) * F n (y + up X (a • v))) (f := fun _ ↦ (0 : ℂ))
    (fun v ↦ χ v * C) (fun n ↦ (integrable_avg hχ X (hF n) y a).aestronglyMeasurable)
    ((integrable_bump hχ).mul_const C)
    (fun n ↦ ae_of_all _ fun v ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ.2.1 v)]
      exact mul_le_mul_of_nonneg_left (hC n _) (hχ.2.1 v))
    (hae.mono fun v hv ↦ by simpa using (hS _ hv).const_mul (χ v : ℂ))
  simpa [planeAvg] using h2

/-- The averages over shrinking balls tend to the value. -/
private theorem avg_tendsto_self {χ : (I → ℝ) → ℝ} (hχ : IsBump χ) (X : M → I → ℝ)
    {f : (I ⊕ M → ℝ) → ℂ} (hf : Continuous f) (C : ℝ) (hC : ∀ y, ‖f y‖ ≤ C) (y : I ⊕ M → ℝ) :
    Tendsto (fun l : ℕ ↦ planeAvg χ ((2 : ℝ)⁻¹ ^ l) X f y) atTop (𝓝 (f y)) := by
  have hpt : ∀ v : I → ℝ, Tendsto (fun l : ℕ ↦ y + up X ((2 : ℝ)⁻¹ ^ l • v)) atTop (𝓝 y) := by
    intro v
    have h1 : Continuous fun t : ℝ ↦ y + up X (t • v) :=
      continuous_const.add ((continuous_up X).comp (continuous_id.smul continuous_const))
    have h2 : y + up X ((0 : ℝ) • v) = y := by
      funext i
      cases i <;> simp [up]
    have h3 := (h1.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
    rw [h2] at h3
    exact h3
  have h2 := tendsto_integral_of_dominated_convergence (μ := (volume : Measure (I → ℝ)))
    (F := fun (l : ℕ) v ↦ (χ v : ℂ) * f (y + up X ((2 : ℝ)⁻¹ ^ l • v)))
    (f := fun v ↦ (χ v : ℂ) * f y)
    (fun v ↦ χ v * C) (fun l ↦ (integrable_avg hχ X hf y _).aestronglyMeasurable)
    ((integrable_bump hχ).mul_const C)
    (fun l ↦ ae_of_all _ fun v ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ.2.1 v)]
      exact mul_le_mul_of_nonneg_left (hC _) (hχ.2.1 v))
    (ae_of_all _ fun v ↦ ((hf.tendsto y).comp (hpt v)).const_mul (χ v : ℂ))
  have h3 : ∫ v, (χ v : ℂ) * f y = f y := by
    rw [integral_mul_const, integral_complex_ofReal, hχ.2.2.2]
    simp
  rw [h3] at h2
  exact h2

private theorem geom_part (r : ℝ) (h0 : 0 < r) (h1 : r < 1) (n : ℕ) :
    ∑ q ∈ Finset.range n, r ^ q ≤ (1 - r)⁻¹ := by
  rw [← tsum_geometric_of_lt_one h0.le h1]
  exact (summable_geometric_of_lt_one h0.le h1).sum_le_tsum _ fun _ _ ↦ by positivity

theorem null_zero {K : Set ((I ⊕ L) ⊕ M → ℝ)} (hK : IsCompact K) (X : M → I → ℝ)
    (D : I ⊕ M → L → ℝ) {x : (I ⊕ L) ⊕ M → ℝ} (hx : x ∈ nullPts (dm I) K (glue X D))
    {χ : (I → ℝ) → ℝ} (hχ : IsBump χ) (Ψ : (I ⊕ M → ℝ) → ℂ) (h : (I ⊕ M → ℝ) → ℝ) (C B κ₁ : ℝ)
    (hκ : 0 < κ₁) (hcont : ∀ i, Continuous (mol Ψ i h)) (hbd : ∀ i y, ‖mol Ψ i h y‖ ≤ C)
    (hoff : ∀ y, y ∉ TD D '' K → Tendsto (fun i ↦ mol Ψ i h y) atTop (𝓝 0))
    (hlim : Tendsto (fun i ↦ mol Ψ i h (TD D x)) atTop (𝓝 (h (TD D x) : ℂ)))
    (hsmall : ∃ i₁ : ℕ, ∀ i ≥ i₁, ∀ l : ℕ,
      ‖planeAvg χ ((2 : ℝ)⁻¹ ^ l) X (fun y ↦ mol Ψ (i + 1) h y - mol Ψ i h y) (TD D x)‖ ≤
        B * (2 : ℝ) ^ (-(κ₁ * i))) :
    h (TD D x) = 0 := by
  set y := TD D x with hy
  obtain ⟨i₁, hi₁⟩ := hsmall
  set r : ℝ := (2 : ℝ) ^ (-κ₁) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hpow : ∀ i : ℕ, (2 : ℝ) ^ (-(κ₁ * i)) = r ^ i := fun i ↦ by
    rw [← neg_mul, Real.rpow_mul_natCast two_pos.le]
  have hstep : ∀ i ≥ i₁, ∀ l n : ℕ,
      ‖planeAvg χ ((2 : ℝ)⁻¹ ^ l) X (mol Ψ (i + n) h) y -
        planeAvg χ ((2 : ℝ)⁻¹ ^ l) X (mol Ψ i h) y‖ ≤
        |B| * r ^ i * ∑ q ∈ Finset.range n, r ^ q := by
    intro i hi l n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hi₁ (i + n) (by omega) l
      rw [avg_sub hχ X (hcont _) (hcont _), hpow] at h1
      have h2 : B * r ^ (i + n) ≤ |B| * r ^ i * r ^ n := by
        rw [pow_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)) (by positivity)
      rw [Finset.sum_range_succ, mul_add, add_comm (|B| * r ^ i * _)]
      refine (norm_sub_le_norm_sub_add_norm_sub _
        (planeAvg χ ((2 : ℝ)⁻¹ ^ l) X (mol Ψ (i + n) h) y) _).trans ?_
      exact add_le_add (h1.trans h2) ih
  set E : ℝ := |B| * (1 - r)⁻¹ with hE
  have hbound : ∀ i ≥ i₁, ∀ l n : ℕ,
      ‖planeAvg χ ((2 : ℝ)⁻¹ ^ l) X (mol Ψ (i + n) h) y -
        planeAvg χ ((2 : ℝ)⁻¹ ^ l) X (mol Ψ i h) y‖ ≤ E * r ^ i := by
    intro i hi l n
    refine (hstep i hi l n).trans ?_
    calc |B| * r ^ i * ∑ q ∈ Finset.range n, r ^ q ≤ |B| * r ^ i * (1 - r)⁻¹ :=
          mul_le_mul_of_nonneg_left (geom_part r hr0 hr1 n) (by positivity)
      _ = E * r ^ i := by rw [hE]; ring
  have havg : ∀ i ≥ i₁, ∀ l : ℕ,
      ‖planeAvg χ ((2 : ℝ)⁻¹ ^ l) X (mol Ψ i h) y‖ ≤ E * r ^ i := by
    intro i hi l
    have h1 := avg_tendsto_zero hχ X (fun n ↦ mol Ψ (i + n) h) (fun n ↦ hcont _) C
      (fun n ↦ hbd _) (TD D '' K) (fun w hw ↦ by
        have h3 := (hoff w hw).comp (tendsto_add_atTop_nat i)
        refine h3.congr fun n ↦ ?_
        simp only [Function.comp, add_comm]) y (flag_null hx)
      (a := (2 : ℝ)⁻¹ ^ l) (by positivity)
    have h2 := (h1.sub_const (planeAvg χ ((2 : ℝ)⁻¹ ^ l) X (mol Ψ i h) y)).norm
    rw [zero_sub, norm_neg] at h2
    exact le_of_tendsto h2 (Eventually.of_forall fun n ↦ hbound i hi l n)
  have hval : ∀ i ≥ i₁, ‖mol Ψ i h y‖ ≤ E * r ^ i := fun i hi ↦
    le_of_tendsto (avg_tendsto_self hχ X (hcont i) C (hbd i) y).norm
      (Eventually.of_forall fun l ↦ havg i hi l)
  have hE0 : Tendsto (fun i : ℕ ↦ E * r ^ i) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul E
  have h0 : Tendsto (fun i ↦ mol Ψ i h y) atTop (𝓝 0) :=
    squeeze_zero_norm' (eventually_atTop.2 ⟨i₁, hval⟩) hE0
  exact_mod_cast tendsto_nhds_unique hlim h0

end NullSec
