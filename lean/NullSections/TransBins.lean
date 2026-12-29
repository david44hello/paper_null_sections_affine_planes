-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Strip
public import NullSections.Gauss
public import NullSections.SliceDefs

/-!
# The Fourier estimate for translations

Bins for the frequency and for its component along the graph.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

/-- The component of a frequency along the graph of `X`. -/
def comp (X : M → I → ℝ) (ξ : I ⊕ M → ℝ) : I → ℝ :=
  fun i ↦ ξ (Sum.inl i) + ∑ a, X a i * ξ (Sum.inr a)

private noncomputable def rad (n : ℕ) : ℝ := 2 ^ n

private theorem rad_pos (n : ℕ) : 0 < rad n := by
  unfold rad
  positivity

private theorem one_le_rad (n : ℕ) : 1 ≤ rad n := by
  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

private theorem rad_mono {p n : ℕ} (h : p ≤ n) : rad p ≤ rad n := by
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h

private theorem rad_add (p n : ℕ) : rad (p + n) = rad p * rad n := by
  exact pow_add _ _ _

private theorem rad_rpow (n : ℕ) (u : ℝ) :
    rad n ^ u = ((2 : ℝ) ^ u) ^ n := by
  unfold rad
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

private theorem exists_rad (x : ℝ) : ∃ n : ℕ, x ≤ rad n := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
  exact ⟨n, hn.le⟩

private noncomputable def level (x : ℝ) : ℕ :=
  Nat.find (exists_rad x)

private theorem le_level (x : ℝ) : x ≤ rad (level x) :=
  Nat.find_spec (exists_rad x)

private theorem level_mono {x y : ℝ} (h : x ≤ y) : level x ≤ level y :=
  Nat.find_min' (exists_rad x) (h.trans (le_level y))

private theorem rad_level_le {x : ℝ} (h : level x ≠ 0) :
    rad (level x) ≤ 2 * x := by
  have hpred : level x - 1 < level x := Nat.sub_lt (Nat.pos_of_ne_zero h) (by decide)
  have hx : ¬ x ≤ rad (level x - 1) := Nat.find_min (exists_rad x) hpred
  have he : level x = level x - 1 + 1 := by omega
  calc
    rad (level x) = rad (level x - 1) * 2 := by
      conv_lhs => rw [he]
      unfold rad
      rw [pow_succ]
    _ ≤ 2 * x := by linarith [lt_of_not_ge hx]

private theorem rad_level_le' {x : ℝ} (hx : 0 ≤ x) :
    rad (level x) ≤ 2 * (1 + x) := by
  by_cases h : level x = 0
  · rw [h]
    simp only [rad, pow_zero]
    linarith
  · linarith [rad_level_le h]

private theorem continuous_comp (X : M → I → ℝ) :
    Continuous (comp X) := by
  unfold comp
  fun_prop

private theorem comp_bound (b : ℝ) (hb : 0 < b) (A : M → I ⊕ L → ℝ)
    (hA : A ∈ closedBall 0 b) (ξ : I ⊕ M → ℝ) :
    ‖comp (fstC A) ξ‖ ≤ (1 + dm M * b) * ‖ξ‖ := by
  have hAb : ‖A‖ ≤ b := by simpa [mem_closedBall, dist_zero_right] using hA
  have hm : 0 ≤ dm M := by unfold dm; positivity
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (1 + dm M * b) * ‖ξ‖)).2
  intro i
  unfold comp fstC
  calc
    ‖ξ (Sum.inl i) + ∑ a, A a (Sum.inl i) * ξ (Sum.inr a)‖
        ≤ ‖ξ (Sum.inl i)‖ + ‖∑ a, A a (Sum.inl i) * ξ (Sum.inr a)‖ :=
      norm_add_le _ _
    _ ≤ ‖ξ‖ + ∑ _a : M, b * ‖ξ‖ := by
      apply add_le_add (norm_le_pi_norm ξ _)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro a _
      rw [norm_mul]
      exact mul_le_mul
        ((norm_le_pi_norm (A a) _).trans ((norm_le_pi_norm A a).trans hAb))
        (norm_le_pi_norm ξ _) (norm_nonneg _) hb.le
    _ = (1 + dm M * b) * ‖ξ‖ := by
      simp [dm]
      <;> ring

private theorem right_norm_le (ξ : I ⊕ M → ℝ) :
    ‖fun a : M ↦ ξ (Sum.inr a)‖ ≤ ‖ξ‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg ξ)).2
  exact fun a ↦ norm_le_pi_norm ξ (Sum.inr a)

private theorem frequency_bound (b : ℝ) (hb : 0 < b) (A : M → I ⊕ L → ℝ)
    (hA : A ∈ closedBall 0 b) (ξ : I ⊕ M → ℝ) :
    1 + max ‖comp (fstC A) ξ‖ ‖fun a : M ↦ ξ (Sum.inr a)‖ ≤
      (1 + dm M * b) * (1 + ‖ξ‖) := by
  have hm : 0 ≤ dm M := by unfold dm; positivity
  have hK : 1 ≤ 1 + dm M * b := by nlinarith
  have hmax :
      max ‖comp (fstC A) ξ‖ ‖fun a : M ↦ ξ (Sum.inr a)‖ ≤
        (1 + dm M * b) * ‖ξ‖ := by
    apply max_le (comp_bound b hb A hA ξ)
    exact (right_norm_le ξ).trans (le_mul_of_one_le_left (norm_nonneg _) hK)
  nlinarith

private theorem one_sub_exp_bound (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ min 1 x := by
  constructor
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  · apply le_min
    · linarith [Real.exp_pos (-x)]
    · linarith [Real.add_one_le_exp (-x)]

private theorem small_power (u κ₀ : ℝ) (hu : 0 < u) (hu1 : u ≤ 1)
    (hκ1 : κ₀ ≤ 1) : u ^ 2 ≤ u ^ κ₀ := by
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_ge hu hu1
  norm_num
  linarith

private theorem damping_bound (a t κ₀ : ℝ) (ha : 0 < a) (ht : 0 < t)
    (hκ : 0 < κ₀) (hκ1 : κ₀ ≤ 1) (η : I → ℝ) (hη : ‖η‖ ≤ t) :
    (1 - Real.exp (-Real.pi * (a ^ 2 * nsq η))) ^ 2 ≤
      (1 + Real.pi * dm I) ^ 2 * (a * t) ^ (2 * κ₀) := by
  have hj : 0 ≤ dm I := by unfold dm; positivity
  have hπ := Real.pi_pos
  have hn := nsq_nonneg η
  have hx : 0 ≤ Real.pi * (a ^ 2 * nsq η) := by positivity
  have hsub := one_sub_exp_bound _ hx
  rw [neg_mul]
  have hnsq : nsq η ≤ dm I * t ^ 2 := by
    exact (nsq_le η).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg η) hη 2) hj)
  have haux : Real.pi * (a ^ 2 * nsq η) ≤ Real.pi * dm I * (a * t) ^ 2 := by
    calc
      _ ≤ Real.pi * (a ^ 2 * (dm I * t ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnsq (sq_nonneg a)) hπ.le
      _ = _ := by ring
  have hat : 0 < a * t := mul_pos ha ht
  have h :
      1 - Real.exp (-(Real.pi * (a ^ 2 * nsq η))) ≤
        (1 + Real.pi * dm I) * (a * t) ^ κ₀ := by
    by_cases hu : a * t ≤ 1
    · calc
        _ ≤ Real.pi * (a ^ 2 * nsq η) := hsub.2.trans (min_le_right _ _)
        _ ≤ Real.pi * dm I * (a * t) ^ 2 := haux
        _ ≤ Real.pi * dm I * (a * t) ^ κ₀ :=
          mul_le_mul_of_nonneg_left (small_power _ _ hat hu hκ1) (by positivity)
        _ ≤ _ := by
          have hp := Real.rpow_nonneg hat.le κ₀
          nlinarith
    · have hu' : 1 ≤ (a * t) ^ κ₀ :=
        Real.one_le_rpow (le_of_not_ge hu) hκ.le
      exact (hsub.2.trans (min_le_left _ _)).trans
        (one_le_mul_of_one_le_of_one_le (by nlinarith) hu')
  calc
    _ ≤ ((1 + Real.pi * dm I) * (a * t) ^ κ₀) ^ 2 :=
      pow_le_pow_left₀ hsub.1 h 2
    _ = _ := by
      rw [mul_pow, mul_comm (2 : ℝ) κ₀, Real.rpow_mul hat.le]
      norm_num

private theorem negative_weight (u s K lam : ℝ) (hu : 0 < u) (hs : 0 < s)
    (hK : 0 < K) (hlam : 0 < lam) (h : s ≤ K * u) :
    u ^ (-lam) ≤ K ^ lam * s ^ (-lam) := by
  have hpow := Real.rpow_le_rpow hs.le h hlam.le
  rw [Real.mul_rpow hK.le hu.le] at hpow
  rw [Real.rpow_neg hu.le, Real.rpow_neg hs.le, ← div_eq_mul_inv]
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hs lam)]
  rw [inv_mul_le_iff₀ (Real.rpow_pos_of_pos hu lam)]
  simpa [mul_comm] using hpow

private noncomputable def weightC (I M : Type*) [Fintype I] [Fintype M]
    (b lam : ℝ) : ℝ :=
  (2 * (1 + dm M * b)) ^ lam * (2 : ℝ) ^ lam * (1 + Real.pi * dm I) ^ 2

private theorem weightC_pos (b lam : ℝ) (hb : 0 < b) :
    0 < weightC I M b lam := by
  unfold weightC dm
  positivity

private theorem weight_bound (b lam κ₀ a s t : ℝ) (hb : 0 < b)
    (hlam : 0 < lam) (hκ : 0 < κ₀) (hκ1 : κ₀ ≤ 1) (ha : 0 < a)
    (hs : 0 < s) (ht : 1 ≤ t) (A : M → I ⊕ L → ℝ)
    (hA : A ∈ closedBall 0 b) (ξ : I ⊕ M → ℝ)
    (hη : ‖comp (fstC A) ξ‖ ≤ t)
    (hfreq : s ≤ 2 * (1 + max ‖comp (fstC A) ξ‖ ‖fun a : M ↦ ξ (Sum.inr a)‖)) :
    (1 + ‖ξ‖) ^ (-lam) * (1 + ‖comp (fstC A) ξ‖) ^ lam *
      (1 - Real.exp (-Real.pi * (a ^ 2 * nsq (comp (fstC A) ξ)))) ^ 2 ≤
        weightC I M b lam * a ^ (2 * κ₀) * s ^ (-lam) * t ^ (lam + 2 * κ₀) := by
  have hm : 0 ≤ dm M := by unfold dm; positivity
  have ht' : 0 < t := by linarith
  have hs' : s ≤ (2 * (1 + dm M * b)) * (1 + ‖ξ‖) := by
    rw [mul_assoc]
    exact hfreq.trans (mul_le_mul_of_nonneg_left (frequency_bound b hb A hA ξ)
      (by norm_num))
  have h₁ := negative_weight (1 + ‖ξ‖) s (2 * (1 + dm M * b)) lam
    (by positivity) hs (by positivity) hlam hs'
  have h₂ : (1 + ‖comp (fstC A) ξ‖) ^ lam ≤ (2 * t) ^ lam :=
    Real.rpow_le_rpow (by positivity) (by linarith) hlam.le
  have h₃ := damping_bound a t κ₀ ha ht' hκ hκ1 (comp (fstC A) ξ) hη
  calc
    _ ≤ ((2 * (1 + dm M * b)) ^ lam * s ^ (-lam)) * (2 * t) ^ lam *
        ((1 + Real.pi * dm I) ^ 2 * (a * t) ^ (2 * κ₀)) := by
      apply mul_le_mul _ h₃ (sq_nonneg _) (by positivity)
      exact mul_le_mul h₁ h₂ (by positivity) (by positivity)
    _ = _ := by
      unfold weightC
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht'.le,
        Real.mul_rpow ha.le ht'.le, Real.rpow_add ht']
      ring

private noncomputable def pushFreq (Q : I → L → ℝ) (η : I → ℝ) : I ⊕ L → ℝ :=
  Sum.elim η (fun l ↦ ∑ i, Q i l * (-η i))

private noncomputable def projFreq (Q : I → L → ℝ) (x : I ⊕ L → ℝ) : I → ℝ :=
  fun i ↦ x (Sum.inl i) - ∑ l, Q i l * x (Sum.inr l)

private theorem continuous_pushFreq :
    Continuous fun p : (I → L → ℝ) × (I → ℝ) ↦ pushFreq p.1 p.2 := by
  apply continuous_pi
  intro i
  cases i <;> simp only [pushFreq, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

private theorem continuous_projFreq (Q : I → L → ℝ) :
    Continuous (projFreq Q) := by
  unfold projFreq
  fun_prop

private theorem dot_pushFreq (Q : I → L → ℝ) (η : I → ℝ) (x : I ⊕ L → ℝ) :
    ∑ i, x i * pushFreq Q η i = ∑ i, projFreq Q x i * η i := by
  simp only [pushFreq, projFreq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.mul_sum, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
  have h :
      (∑ l, ∑ i, x (Sum.inr l) * (Q i l * -η i)) =
        -(∑ i, ∑ l, Q i l * x (Sum.inr l) * η i) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro l _
    ring
  rw [h, sub_eq_add_neg]

private theorem dot_comp (X : M → I → ℝ) (x ξ : I ⊕ M → ℝ) :
    ∑ i, x i * ξ i =
      (∑ i, x (Sum.inl i) * comp X ξ i) +
        ∑ a, PA X x a * ξ (Sum.inr a) := by
  simp only [comp, PA, Fintype.sum_sum_type, mul_add, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  have h :
      (∑ i, ∑ a, x (Sum.inl i) * (X a i * ξ (Sum.inr a))) =
        ∑ a, ∑ i, X a i * x (Sum.inl i) * ξ (Sum.inr a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  rw [h]
  ring

private noncomputable def liftMap (U : (κ ⊕ M → ℝ) → (ι → ℝ))
    (A : M → κ → ℝ) (x : κ ⊕ M → ℝ) : ι ⊕ M → ℝ :=
  Sum.elim (U x) (PA A x)

private noncomputable def firstPart (x : κ ⊕ M → ℝ) : κ → ℝ :=
  fun i ↦ x (Sum.inl i)

private theorem continuous_firstPart :
    Continuous (firstPart : (κ ⊕ M → ℝ) → (κ → ℝ)) := by
  unfold firstPart
  fun_prop

private theorem continuous_liftMap (U : (κ ⊕ M → ℝ) → (ι → ℝ))
    (hU : Continuous U) (A : M → κ → ℝ) :
    Continuous (liftMap U A) := by
  have hP := continuous_PA A
  apply continuous_pi
  intro i
  cases i <;> simp only [liftMap, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

private theorem ft_liftMap (σ : Measure (κ ⊕ M → ℝ))
    (U : (κ ⊕ M → ℝ) → (ι → ℝ)) (hU : Continuous U) (A : M → κ → ℝ)
    (η : ι → ℝ) (ζ : M → ℝ) :
    ft (σ.map (liftMap U A)) (Sum.elim η ζ) =
      ∫ x, Complex.exp
        (((-(2 * Real.pi * ((∑ i, U x i * η i) + ∑ m, PA A x m * ζ m)) : ℝ) : ℂ) *
          Complex.I) ∂σ := by
  unfold ft
  rw [integral_map (continuous_liftMap U hU A).measurable.aemeasurable]
  · simp only [liftMap, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  · apply Continuous.aestronglyMeasurable
    fun_prop

private theorem ft_shear (σ : Measure ((I ⊕ L) ⊕ M → ℝ)) (A : M → I ⊕ L → ℝ)
    (Q : I → L → ℝ) (ξ : I ⊕ M → ℝ) :
    ft (σ.map (TD (toD A Q))) ξ =
      ft (σ.map (liftMap firstPart A))
        (Sum.elim (pushFreq Q (comp (fstC A) ξ)) (fun a ↦ ξ (Sum.inr a))) := by
  rw [ft_liftMap σ firstPart continuous_firstPart A]
  unfold ft
  rw [integral_map (continuous_TD (toD A Q)).measurable.aemeasurable]
  · apply integral_congr_ae
    filter_upwards with x
    rw [dot_comp (fstC A), PA_TD, glue_toD, dot_pushFreq]
    rfl
  · apply Continuous.aestronglyMeasurable
    fun_prop

private theorem ft_pushFreq (σ : Measure ((I ⊕ L) ⊕ M → ℝ)) (A : M → I ⊕ L → ℝ)
    (Q : I → L → ℝ) (η : I → ℝ) (ζ : M → ℝ) :
    ft (σ.map (liftMap firstPart A)) (Sum.elim (pushFreq Q η) ζ) =
      ft (σ.map (liftMap (fun x ↦ projFreq Q (firstPart x)) A)) (Sum.elim η ζ) := by
  have hU : Continuous (fun x : (I ⊕ L) ⊕ M → ℝ ↦ projFreq Q (firstPart x)) :=
    (continuous_projFreq Q).comp continuous_firstPart
  rw [ft_liftMap σ firstPart continuous_firstPart A, ft_liftMap σ _ hU A]
  apply integral_congr_ae
  filter_upwards with x
  rw [dot_pushFreq]

private noncomputable def bell (t : ℝ) (x : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-Real.pi * (nsq x / t ^ 2)))

private theorem measurable_bell (t : ℝ) :
    Measurable (bell t : (ι → ℝ) → ℝ≥0∞) := by
  unfold bell nsq
  fun_prop

private theorem bell_le_one (t : ℝ) (x : ι → ℝ) : bell t x ≤ 1 := by
  unfold bell
  apply ENNReal.ofReal_le_one.mpr
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le)
    (div_nonneg (nsq_nonneg x) (sq_nonneg t))

private noncomputable def bellC (ι : Type*) [Fintype ι] (c : ℝ) : ℝ :=
  Real.exp (Real.pi * (dm ι * c ^ 2))

private theorem bellC_pos (ι : Type*) [Fintype ι] (c : ℝ) :
    0 < bellC ι c := Real.exp_pos _

private theorem bell_lower (t c : ℝ) (ht : 0 < t) (hc : 0 ≤ c)
    (x : ι → ℝ) (hx : ‖x‖ ≤ c * t) :
    1 ≤ ENNReal.ofReal (bellC ι c) * bell t x := by
  have hd : 0 ≤ dm ι := by unfold dm; positivity
  have hn : nsq x / t ^ 2 ≤ dm ι * c ^ 2 := by
    rw [div_le_iff₀ (by positivity : 0 < t ^ 2)]
    calc
      _ ≤ dm ι * ‖x‖ ^ 2 := nsq_le _
      _ ≤ dm ι * (c * t) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) hd
      _ = _ := by ring
  unfold bellC bell
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply ENNReal.one_le_ofReal.mpr
  apply Real.one_le_exp_iff.mpr
  nlinarith [Real.pi_pos]

private theorem bell_unit_lower (t : ℝ) (ht : 0 < t) (x : ι → ℝ) (hx : ‖x‖ ≤ t) :
    1 ≤ ENNReal.ofReal (bellC ι 1) * bell t x := by
  exact bell_lower t 1 ht (by norm_num) x (by simpa using hx)

private theorem bell_sum (t : ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    bell t (Sum.elim x y) = bell t x * bell t y := by
  unfold bell nsq
  rw [Fintype.sum_sum_type, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 2
  ring

private theorem firstPart_sub_norm (x z : κ ⊕ M → ℝ)
    (hx : x ∈ closedBall 0 (1 / 2)) (hz : z ∈ closedBall 0 (1 / 2)) :
    ‖firstPart x - firstPart z‖ ≤ 1 := by
  have hx' : ‖x‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_zero_right] using hx
  have hz' : ‖z‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_zero_right] using hz
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
  intro i
  change ‖x (Sum.inl i) - z (Sum.inl i)‖ ≤ 1
  exact (norm_sub_le _ _).trans (by
    linarith [norm_le_pi_norm x (Sum.inl i), norm_le_pi_norm z (Sum.inl i)])

private noncomputable def physical (σ : Measure (κ ⊕ M → ℝ))
    (U : (κ ⊕ M → ℝ) → (ι → ℝ)) (A : M → κ → ℝ) (s t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ z, bell s⁻¹ (PA A x - PA A z) * bell t⁻¹ (U x - U z) ∂σ ∂σ

private theorem physical_eq (σ : Measure (κ ⊕ M → ℝ))
    (A : M → κ → ℝ) (s t : ℝ) :
    physical σ firstPart A s t =
      ∫⁻ x, ∫⁻ z, ENNReal.ofReal (Real.exp (-Real.pi *
        (nsq (PA A (x - z)) / (s⁻¹) ^ 2 +
          (∑ i, (x (Sum.inl i) - z (Sum.inl i)) ^ 2) / (t⁻¹) ^ 2))) ∂σ ∂σ := by
  unfold physical
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro z
  unfold bell
  rw [PA_sub, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_add]
  rfl

private theorem physical_low (σ : Measure (κ ⊕ M → ℝ)) [IsFiniteMeasure σ]
    (hσ : σ (closedBall 0 (1 / 2))ᶜ = 0)
    (U : (κ ⊕ M → ℝ) → (ι → ℝ)) (A : M → κ → ℝ) (s : ℝ) :
    physical σ U A s 1 ≤
      ENNReal.ofReal (bellC κ 1) * physical σ firstPart A s 1 := by
  have hs : ∀ᵐ x ∂σ, x ∈ closedBall 0 (1 / 2) := by
    rw [ae_iff]
    exact hσ
  unfold physical
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hs] with x hx
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hs] with z hz
  rw [inv_one]
  have h := bell_unit_lower 1 (by norm_num) (firstPart x - firstPart z)
    (firstPart_sub_norm x z hx hz)
  calc
    _ ≤ bell s⁻¹ (PA A x - PA A z) * 1 :=
      mul_le_mul_right (bell_le_one _ _) _
    _ ≤ bell s⁻¹ (PA A x - PA A z) *
        (ENNReal.ofReal (bellC κ 1) * bell 1 (firstPart x - firstPart z)) :=
      mul_le_mul_right h _
    _ = _ := by ac_rfl

private noncomputable def spectrum (ρ : Measure (κ ⊕ M → ℝ))
    (v : κ → ℝ) (ζ : M → ℝ) : ℝ≥0∞ :=
  ‖ft ρ (Sum.elim v ζ)‖ₑ ^ 2

private theorem continuous_join :
    Continuous fun p : (ι → ℝ) × (κ → ℝ) ↦ Sum.elim p.1 p.2 := by
  apply continuous_pi
  intro i
  cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

private theorem measurable_spectrum (ρ : Measure (κ ⊕ M → ℝ)) [IsFiniteMeasure ρ] :
    Measurable fun p : (κ → ℝ) × (M → ℝ) ↦ spectrum ρ p.1 p.2 := by
  have h := (continuous_ft ρ).comp
    (continuous_join (ι := κ) (κ := M))
  unfold spectrum
  exact h.measurable.enorm.pow_const 2

private theorem pair_volume (f : ((ι → ℝ) × (κ → ℝ)) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f p) = ∫⁻ x : ι → ℝ, ∫⁻ y : κ → ℝ, f (x, y) := by
  exact lintegral_prod (μ := volume) (ν := volume) f hf.aemeasurable

open MeasureTheory.Measure in
private theorem split_volume (f : (ι ⊕ κ → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z = ∫⁻ x : ι → ℝ, ∫⁻ y : κ → ℝ, f (Sum.elim x y) := by
  have h := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ κ ↦ ℝ)
  calc
    _ = ∫⁻ p : (ι → ℝ) × (κ → ℝ), f (Sum.elim p.1 p.2) := by
      rw [← h.map_eq, lintegral_map hf h.measurable]
      apply lintegral_congr
      intro p
      apply congrArg f
      funext i
      cases i <;> rfl
    _ = _ := pair_volume _ (hf.comp continuous_join.measurable)

private theorem weighted_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (w : α → ℝ≥0∞) (f : α × β → ℝ≥0∞) (hw : Measurable w) (hf : Measurable f) :
    (∫⁻ x, w x * (∫⁻ y, f (x, y) ∂ν) ∂μ) =
      ∫⁻ y, ∫⁻ x, w x * f (x, y) ∂μ ∂ν := by
  have hm : Measurable (Function.uncurry
      (fun (x : α) (y : β) ↦ w x * f (x, y))) :=
    (hw.comp measurable_fst).mul hf
  refine Eq.trans ?_ (lintegral_lintegral_swap (μ := μ) (ν := ν) hm.aemeasurable)
  apply lintegral_congr
  intro x
  have hp : Measurable fun y : β ↦ (x, y) := measurable_const.prodMk measurable_id
  exact (lintegral_const_mul (w x) (hf.comp hp)).symm

private theorem shear_volume (X : M → I → ℝ)
    (f : ((I → ℝ) × (M → ℝ)) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ξ : I ⊕ M → ℝ, f (comp X ξ, fun a ↦ ξ (Sum.inr a)) =
      ∫⁻ p : (I → ℝ) × (M → ℝ), f p := by
  have hc := continuous_comp X
  have hm : Measurable fun ξ : I ⊕ M → ℝ ↦ f (comp X ξ, fun a ↦ ξ (Sum.inr a)) := by
    exact hf.comp (hc.measurable.prodMk (by fun_prop))
  rw [split_volume _ hm, pair_volume f hf]
  let v : (M → ℝ) → (I → ℝ) := fun ζ i ↦ ∑ a, X a i * ζ a
  change (∫⁻ η : I → ℝ, ∫⁻ ζ : M → ℝ, f (η + v ζ, ζ)) =
    ∫⁻ η : I → ℝ, ∫⁻ ζ : M → ℝ, f (η, ζ)
  have hv : Continuous v := by unfold v; fun_prop
  have hp : Measurable fun p : (I → ℝ) × (M → ℝ) ↦ (p.1 + v p.2, p.2) := by
    fun_prop
  have hm' : Measurable fun p : (I → ℝ) × (M → ℝ) ↦ f (p.1 + v p.2, p.2) :=
    hf.comp hp
  rw [lintegral_lintegral_swap (f := fun η ζ ↦ f (η + v ζ, ζ)) hm'.aemeasurable,
    lintegral_lintegral_swap (f := fun η ζ ↦ f (η, ζ)) hf.aemeasurable]
  apply lintegral_congr
  intro ζ
  exact lintegral_add_right_eq_self (fun η ↦ f (η, ζ)) (v ζ)

private theorem gauss_freq_split (s t : ℝ) (v : ι → ℝ) (ζ : M → ℝ) :
    ENNReal.ofReal (Real.exp (-Real.pi *
      ∑ i, (Sum.elim (fun _ : ι ↦ t⁻¹) (fun _ : M ↦ s⁻¹) i *
        Sum.elim v ζ i) ^ 2)) = bell t v * bell s ζ := by
  unfold bell nsq
  rw [Fintype.sum_sum_type, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_pow, ← Finset.mul_sum]
  congr 2
  simp only [div_eq_mul_inv, inv_pow]
  ring

private theorem gauss_space_split (s t : ℝ) (x z : ι ⊕ M → ℝ) :
    ENNReal.ofReal (Real.exp (-Real.pi *
      ∑ i, ((x i - z i) / Sum.elim (fun _ : ι ↦ t⁻¹) (fun _ : M ↦ s⁻¹) i) ^ 2)) =
      bell s⁻¹ ((fun a ↦ x (Sum.inr a)) - (fun a ↦ z (Sum.inr a))) *
        bell t⁻¹ (firstPart x - firstPart z) := by
  unfold bell nsq firstPart
  rw [Fintype.sum_sum_type, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, div_pow, ← Finset.sum_div]
  congr 2
  ring

private theorem gauss_prod_split (s t : ℝ) :
    (∏ i : ι ⊕ M, (Sum.elim (fun _ : ι ↦ t⁻¹) (fun _ : M ↦ s⁻¹) i)⁻¹) =
      t ^ Fintype.card ι * s ^ Fintype.card M := by
  rw [Fintype.prod_sum_type]
  simp

private theorem rpow_card (t : ℝ) (ι : Type*) [Fintype ι] :
    t ^ dm ι = t ^ Fintype.card ι := by
  exact Real.rpow_natCast _ _

private theorem gaussian_lift (σ : Measure (κ ⊕ M → ℝ)) [IsFiniteMeasure σ]
    (U : (κ ⊕ M → ℝ) → (ι → ℝ)) (hU : Continuous U) (A : M → κ → ℝ)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (∫⁻ v : ι → ℝ, ∫⁻ ζ : M → ℝ,
      bell t v * bell s ζ * spectrum (σ.map (liftMap U A)) v ζ) =
        ENNReal.ofReal (t ^ dm ι * s ^ dm M) * physical σ U A s t := by
  let T : ι ⊕ M → ℝ := Sum.elim (fun _ ↦ t⁻¹) (fun _ ↦ s⁻¹)
  have hT : ∀ i, 0 < T i := by
    intro i
    cases i <;> simp [T, ht, hs]
  let ρ := σ.map (liftMap U A)
  have hρ : IsFiniteMeasure ρ := by unfold ρ; infer_instance
  have h := lintegral_ft_gauss ρ T hT
  have hft := continuous_ft ρ
  have hf : Measurable fun ξ : ι ⊕ M → ℝ ↦
      ‖ft ρ ξ‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, (T i * ξ i) ^ 2)) := by
    fun_prop
  rw [split_volume _ hf] at h
  have hprod : (∏ i, (T i)⁻¹) = t ^ dm ι * s ^ dm M := by
    rw [rpow_card, rpow_card]
    exact gauss_prod_split s t
  rw [hprod] at h
  calc
    _ = ∫⁻ v : ι → ℝ, ∫⁻ ζ : M → ℝ,
        ‖ft ρ (Sum.elim v ζ)‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, (T i * Sum.elim v ζ i) ^ 2)) := by
      apply lintegral_congr
      intro v
      apply lintegral_congr
      intro ζ
      unfold T
      rw [gauss_freq_split, mul_comm]
      rfl
    _ = _ := by
      rw [h]
      congr 1
      let F : (ι ⊕ M → ℝ) → (ι ⊕ M → ℝ) → ℝ≥0∞ :=
        fun x z ↦ ENNReal.ofReal (Real.exp
          (-Real.pi * ∑ i, ((x i - z i) / T i) ^ 2))
      have hF : Measurable (Function.uncurry F) := by
        unfold Function.uncurry F
        fun_prop
      have hG : Measurable fun x ↦ ∫⁻ z, F x z ∂ρ :=
        hF.lintegral_prod_right'
      have hmap := (continuous_liftMap U hU A).measurable
      change (∫⁻ x, ∫⁻ z, F x z ∂ρ ∂(σ.map (liftMap U A))) = _
      rw [lintegral_map hG hmap]
      unfold physical
      apply lintegral_congr
      intro x
      have hFx : Measurable (F (liftMap U A x)) := by
        unfold F
        fun_prop
      unfold ρ
      rw [lintegral_map hFx hmap]
      apply lintegral_congr
      intro z
      unfold F T
      rw [gauss_space_split]
      rfl

private noncomputable def qvol (I L : Type*) [Fintype I] [Fintype L] :=
  (volume (closedBall (0 : I → L → ℝ) 1)).toReal

private theorem qvol_nonneg (I L : Type*) [Fintype I] [Fintype L] :
    0 ≤ qvol I L := ENNReal.toReal_nonneg

private theorem qvol_eq (I L : Type*) [Fintype I] [Fintype L] :
    ENNReal.ofReal (qvol I L) = volume (closedBall (0 : I → L → ℝ) 1) := by
  unfold qvol
  exact ENNReal.ofReal_toReal (measure_closedBall_lt_top.ne)

private noncomputable def average (ρ : Measure ((I ⊕ L) ⊕ M → ℝ))
    (p : (I → ℝ) × (M → ℝ)) : ℝ≥0∞ :=
  ∫⁻ Q in closedBall (0 : I → L → ℝ) 1, spectrum ρ (pushFreq Q p.1) p.2

private noncomputable def wide (ρ : Measure ((I ⊕ L) ⊕ M → ℝ))
    (t : ℝ) (p : (I → ℝ) × (M → ℝ)) : ℝ≥0∞ :=
  ∫⁻ y : L → ℝ, bell t y * spectrum ρ (Sum.elim p.1 y) p.2

private noncomputable def profile (ρ : Measure ((I ⊕ L) ⊕ M → ℝ))
    (l : ℕ) (p : (I → ℝ) × (M → ℝ)) : ℝ≥0∞ :=
  if l = 0 then average ρ p else wide ρ (rad l) p

private noncomputable def band (ρ : Measure ((I ⊕ L) ⊕ M → ℝ))
    (n l : ℕ) (p : (I → ℝ) × (M → ℝ)) : ℝ≥0∞ :=
  bell (rad l) p.1 * bell (rad n) p.2 * profile ρ l p

set_option maxHeartbeats 2000000 in
private theorem measurable_spectrum_at {α : Type*} [MeasurableSpace α]
    (ρ : Measure (κ ⊕ M → ℝ)) [IsFiniteMeasure ρ]
    {v : α → κ → ℝ} {ζ : α → M → ℝ}
    (hp : Measurable fun p ↦ (v p, ζ p)) :
    Measurable fun p ↦ spectrum ρ (v p) (ζ p) := by
  have h := (continuous_ft ρ).measurable.comp
    ((continuous_join (ι := κ) (κ := M)).measurable.comp hp)
  unfold spectrum
  exact h.enorm.pow_const 2

set_option maxHeartbeats 2000000 in
private theorem measurable_push_spectrum (ρ : Measure ((I ⊕ L) ⊕ M → ℝ))
    [IsFiniteMeasure ρ] :
    Measurable fun p : ((I → ℝ) × (M → ℝ)) × (I → L → ℝ) ↦
      spectrum ρ (pushFreq p.2 p.1.1) p.1.2 := by
  have h := continuous_pushFreq (I := I) (L := L)
  have hp : Measurable fun p : ((I → ℝ) × (M → ℝ)) × (I → L → ℝ) ↦
      (pushFreq p.2 p.1.1, p.1.2) :=
    (h.measurable.comp (measurable_snd.prodMk
      (measurable_fst.comp measurable_fst))).prodMk (measurable_snd.comp measurable_fst)
  exact measurable_spectrum_at ρ hp

set_option maxHeartbeats 2000000 in
private theorem measurable_push_slice (ρ : Measure ((I ⊕ L) ⊕ M → ℝ))
    [IsFiniteMeasure ρ] (Q : I → L → ℝ) :
    Measurable fun p : (I → ℝ) × (M → ℝ) ↦ spectrum ρ (pushFreq Q p.1) p.2 := by
  have h := continuous_pushFreq (I := I) (L := L)
  have hp : Measurable fun p : (I → ℝ) × (M → ℝ) ↦ (pushFreq Q p.1, p.2) :=
    (h.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd
  exact measurable_spectrum_at ρ hp

private theorem swap_average (ρ : Measure ((I ⊕ L) ⊕ M → ℝ))
    [IsFiniteMeasure ρ] (w : ((I → ℝ) × (M → ℝ)) → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ p, w p * average ρ p) =
      ∫⁻ Q in closedBall (0 : I → L → ℝ) 1,
        ∫⁻ p : (I → ℝ) × (M → ℝ), w p * spectrum ρ (pushFreq Q p.1) p.2 := by
  exact weighted_swap volume (volume.restrict (closedBall (0 : I → L → ℝ) 1))
    w _ hw (measurable_push_spectrum ρ)

private theorem measurable_average (ρ : Measure ((I ⊕ L) ⊕ M → ℝ))
    [IsFiniteMeasure ρ] : Measurable (average ρ) := by
  unfold average
  exact (measurable_push_spectrum ρ).lintegral_prod_right'

set_option maxHeartbeats 2000000 in
private theorem measurable_wide_integrand (ρ : Measure ((I ⊕ L) ⊕ M → ℝ))
    [IsFiniteMeasure ρ] (t : ℝ) :
    Measurable fun p : ((I → ℝ) × (M → ℝ)) × (L → ℝ) ↦
      bell t p.2 * spectrum ρ (Sum.elim p.1.1 p.2) p.1.2 := by
  have hp : Measurable fun p : ((I → ℝ) × (M → ℝ)) × (L → ℝ) ↦
      (Sum.elim p.1.1 p.2, p.1.2) :=
    (continuous_join.measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst)
  exact ((measurable_bell t).comp measurable_snd).mul (measurable_spectrum_at ρ hp)

private theorem measurable_wide (ρ : Measure ((I ⊕ L) ⊕ M → ℝ))
    [IsFiniteMeasure ρ] (t : ℝ) : Measurable (wide ρ t) := by
  exact (measurable_wide_integrand ρ t).lintegral_prod_right'

private theorem measurable_bells (s t : ℝ) :
    Measurable fun p : (ι → ℝ) × (M → ℝ) ↦ bell t p.1 * bell s p.2 :=
  ((measurable_bell t).comp measurable_fst).mul ((measurable_bell s).comp measurable_snd)

private theorem measurable_band (ρ : Measure ((I ⊕ L) ⊕ M → ℝ))
    [IsFiniteMeasure ρ] (n l : ℕ) : Measurable (band ρ n l) := by
  have hp : Measurable (profile ρ l) := by
    by_cases h : l = 0
    · have he : profile ρ l = average ρ := by
        funext p
        simp only [profile, if_pos h]
      rw [he]
      exact measurable_average ρ
    · have he : profile ρ l = wide ρ (rad l) := by
        funext p
        simp only [profile, if_neg h]
      rw [he]
      exact measurable_wide ρ (rad l)
  exact (measurable_bells (rad n) (rad l)).mul hp

set_option maxHeartbeats 2000000 in
private theorem wide_integral (ρ : Measure ((I ⊕ L) ⊕ M → ℝ))
    [IsFiniteMeasure ρ] (s t : ℝ) :
    (∫⁻ p : (I → ℝ) × (M → ℝ), bell t p.1 * bell s p.2 * wide ρ t p) =
      ∫⁻ v : I ⊕ L → ℝ, ∫⁻ ζ : M → ℝ, bell t v * bell s ζ * spectrum ρ v ζ := by
  have hleft : Measurable fun p : (I → ℝ) × (M → ℝ) ↦
      bell t p.1 * bell s p.2 * wide ρ t p :=
    (measurable_bells s t).mul (measurable_wide ρ t)
  have hfull : Measurable fun p : (I ⊕ L → ℝ) × (M → ℝ) ↦
      bell t p.1 * bell s p.2 * spectrum ρ p.1 p.2 :=
    (measurable_bells s t).mul (measurable_spectrum ρ)
  have hright : Measurable fun v : I ⊕ L → ℝ ↦
      ∫⁻ ζ : M → ℝ, bell t v * bell s ζ * spectrum ρ v ζ :=
    hfull.lintegral_prod_right'
  rw [pair_volume _ hleft, split_volume _ hright]
  apply lintegral_congr
  intro η
  have hw : Measurable fun ζ : M → ℝ ↦ bell t η * bell s ζ :=
    measurable_const.mul (measurable_bell s)
  have hp : Measurable fun p : (M → ℝ) × (L → ℝ) ↦ (Sum.elim η p.2, p.1) :=
    ((continuous_join (ι := I) (κ := L)).measurable.comp
      (measurable_const.prodMk measurable_snd)).prodMk measurable_fst
  have hf : Measurable fun p : (M → ℝ) × (L → ℝ) ↦
      bell t p.2 * spectrum ρ (Sum.elim η p.2) p.1 :=
    ((measurable_bell t).comp measurable_snd).mul (measurable_spectrum_at ρ hp)
  refine (weighted_swap volume volume _ _ hw hf).trans ?_
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro ζ
  rw [bell_sum]
  ac_rfl

private theorem average_integral (ρ : Measure ((I ⊕ L) ⊕ M → ℝ))
    [IsFiniteMeasure ρ] (s t : ℝ) :
    (∫⁻ p : (I → ℝ) × (M → ℝ), bell t p.1 * bell s p.2 * average ρ p) =
      ∫⁻ Q in closedBall (0 : I → L → ℝ) 1,
        ∫⁻ η : I → ℝ, ∫⁻ ζ : M → ℝ,
          bell t η * bell s ζ * spectrum ρ (pushFreq Q η) ζ := by
  have hw := measurable_bells (ι := I) (M := M) s t
  refine (swap_average ρ _ hw).trans ?_
  apply lintegral_congr
  intro Q
  exact pair_volume _ (hw.mul (measurable_push_slice ρ Q))

private noncomputable def bandC (I L : Type*) [Fintype I] [Fintype L] : ℝ :=
  1 + qvol I L * bellC (I ⊕ L) 1

private theorem one_le_bandC (I L : Type*) [Fintype I] [Fintype L] :
    1 ≤ bandC I L := by
  unfold bandC
  exact le_add_of_nonneg_right (mul_nonneg (qvol_nonneg _ _) (bellC_pos _ _).le)

private theorem bandC_pos (I L : Type*) [Fintype I] [Fintype L] :
    0 < bandC I L := lt_of_lt_of_le zero_lt_one (one_le_bandC I L)

private theorem low_inner (σ : Measure ((I ⊕ L) ⊕ M → ℝ)) [IsFiniteMeasure σ]
    (hσ : σ (closedBall 0 (1 / 2))ᶜ = 0) (A : M → I ⊕ L → ℝ)
    (s : ℝ) (hs : 0 < s) (Q : I → L → ℝ) :
    (∫⁻ η : I → ℝ, ∫⁻ ζ : M → ℝ,
      bell 1 η * bell s ζ *
        spectrum (σ.map (liftMap firstPart A)) (pushFreq Q η) ζ) ≤
      ENNReal.ofReal (s ^ dm M) * ENNReal.ofReal (bellC (I ⊕ L) 1) *
        physical σ firstPart A s 1 := by
  let U := fun x : (I ⊕ L) ⊕ M → ℝ ↦ projFreq Q (firstPart x)
  have hU : Continuous U := (continuous_projFreq Q).comp continuous_firstPart
  calc
    _ = ∫⁻ η : I → ℝ, ∫⁻ ζ : M → ℝ,
        bell 1 η * bell s ζ *
          spectrum (σ.map (liftMap U A)) η ζ := by
      apply lintegral_congr
      intro η
      apply lintegral_congr
      intro ζ
      unfold spectrum U
      rw [ft_pushFreq]
    _ = ENNReal.ofReal (s ^ dm M) * physical σ U A s 1 := by
      rw [gaussian_lift σ U hU A s 1 hs (by norm_num), Real.one_rpow, one_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_right (physical_low σ hσ U A s) _

private theorem band_integral (σ : Measure ((I ⊕ L) ⊕ M → ℝ)) [IsFiniteMeasure σ]
    (hσ : σ (closedBall 0 (1 / 2))ᶜ = 0) (A : M → I ⊕ L → ℝ) (n l : ℕ) :
    (∫⁻ p, band (σ.map (liftMap firstPart A)) n l p) ≤
      ENNReal.ofReal (bandC I L * (rad l ^ dm (I ⊕ L) * rad n ^ dm M)) *
        physical σ firstPart A (rad n) (rad l) := by
  have hs := rad_pos n
  have ht := rad_pos l
  have hC := bandC_pos I L
  by_cases hl : l = 0
  · subst l
    simp only [band, profile, if_true, rad, pow_zero, Real.one_rpow, one_mul]
    rw [average_integral]
    have hq := qvol_nonneg I L
    have hc := bellC_pos (I ⊕ L) 1
    calc
      _ ≤ ∫⁻ _Q in closedBall (0 : I → L → ℝ) 1,
          ENNReal.ofReal ((2 : ℝ) ^ n ^ (1 : ℕ)) ^ (0 : ℕ) *
            (ENNReal.ofReal (rad n ^ dm M) * ENNReal.ofReal (bellC (I ⊕ L) 1) *
              physical σ firstPart A (rad n) 1) := by
        apply lintegral_mono
        intro Q
        rw [pow_zero, one_mul]
        exact low_inner σ hσ A (rad n) hs Q
      _ ≤ _ := by
        rw [pow_zero, one_mul, setLIntegral_const, ← qvol_eq]
        have hcoef : qvol I L * bellC (I ⊕ L) 1 ≤ bandC I L := by
          unfold bandC
          linarith
        calc
          _ = ENNReal.ofReal
              ((qvol I L * bellC (I ⊕ L) 1) * rad n ^ dm M) *
                physical σ firstPart A (rad n) 1 := by
            rw [ENNReal.ofReal_mul (mul_nonneg hq hc.le), ENNReal.ofReal_mul hq]
            ac_rfl
          _ ≤ _ := by
            apply mul_le_mul_left
            apply ENNReal.ofReal_le_ofReal
            exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hs.le _)
  · simp only [band, profile, if_neg hl]
    rw [wide_integral, gaussian_lift σ firstPart continuous_firstPart A _ _ hs ht]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    exact le_mul_of_one_le_left (by positivity) (one_le_bandC I L)

private theorem strip_gaussian (C t : ℝ) (hC : 0 < C) (ht : 0 < t)
    (η : I → ℝ) (hη : ‖η‖ ≤ t) (f : (L → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y in closedBall 0 (C * ‖η‖), f y) ≤
      ENNReal.ofReal (bellC L C) * ∫⁻ y, bell t y * f y := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (setLIntegral_le_lintegral (closedBall 0 (C * ‖η‖)) _)
  apply setLIntegral_mono' measurableSet_closedBall
  intro y hy
  have hy' : ‖y‖ ≤ C * t := by
    have hy'' : ‖y‖ ≤ C * ‖η‖ := by
      simpa [mem_closedBall, dist_zero_right] using hy
    exact hy''.trans (mul_le_mul_of_nonneg_left hη hC.le)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left' (bell_lower t C ht hC.le y hy')

private noncomputable def stripC (L : Type*) [Fintype L] (C : ℝ) :=
  1 + C * (2 : ℝ) ^ dm L * bellC L C

private theorem stripC_pos (C : ℝ) (hC : 0 < C) : 0 < stripC L C := by
  have h := bellC_pos L C
  unfold stripC
  positivity

private theorem strip_factor (t u : ℝ) (ht : 0 < t) (hu : 0 < u)
    (h : t ≤ 2 * u) :
    u ^ (-dm L) ≤ (2 : ℝ) ^ dm L * t ^ (-dm L) := by
  have hd : 0 ≤ dm L := by unfold dm; positivity
  have hp := Real.rpow_le_rpow ht.le h hd
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hu.le] at hp
  rw [Real.rpow_neg hu.le, Real.rpow_neg ht.le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos ht _), inv_mul_le_iff₀ (Real.rpow_pos_of_pos hu _)]
  simpa [mul_comm] using hp

set_option maxHeartbeats 2000000 in
private theorem average_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure ((I ⊕ L) ⊕ M → ℝ)), IsFiniteMeasure ρ →
        ∀ (p : (I → ℝ) × (M → ℝ)) (l : ℕ), ‖p.1‖ ≤ rad l →
          (l ≠ 0 → rad l ≤ 2 * ‖p.1‖) →
          average ρ p ≤ ENNReal.ofReal (C * rad l ^ (-dm L)) * profile ρ l p := by
  obtain ⟨C, hC, hdot⟩ :=
    lintegral_dot_le (ι := I) (L := L) 1 (by norm_num)
  refine ⟨stripC L C, stripC_pos C hC, ?_⟩
  intro ρ hρ p l hη hl
  letI : IsFiniteMeasure ρ := hρ
  have ht := rad_pos l
  have hc := bellC_pos L C
  by_cases h : l = 0
  · subst l
    simp only [profile, if_true, rad, pow_zero, Real.one_rpow, mul_one]
    apply le_mul_of_one_le_left'
    apply ENNReal.one_le_ofReal.mpr
    unfold stripC
    exact le_add_of_nonneg_right (by positivity)
  · have hu : 0 < ‖p.1‖ := by linarith [hl h]
    have hne : -p.1 ≠ 0 := neg_ne_zero.mpr (norm_pos_iff.mp hu)
    let f : (L → ℝ) → ℝ≥0∞ := fun y ↦ spectrum ρ (Sum.elim p.1 y) p.2
    have hf : Measurable f := by
      have hp : Measurable fun y : L → ℝ ↦ (Sum.elim p.1 y, p.2) :=
        (continuous_join.measurable.comp
          (measurable_const.prodMk measurable_id)).prodMk measurable_const
      exact measurable_spectrum_at ρ hp
    have hd := hdot (-p.1) hne f hf
    rw [norm_neg] at hd
    have hfac := strip_factor (L := L) _ _ ht hu (hl h)
    have hcoef :
        C * ‖p.1‖ ^ (-dm L) * bellC L C ≤ stripC L C * rad l ^ (-dm L) := by
      calc
        _ ≤ C * ((2 : ℝ) ^ dm L * rad l ^ (-dm L)) * bellC L C :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hC.le) hc.le
        _ = (C * (2 : ℝ) ^ dm L * bellC L C) * rad l ^ (-dm L) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          unfold stripC
          linarith
    simp only [profile, if_neg h]
    calc
      average ρ p ≤ ENNReal.ofReal (C * ‖p.1‖ ^ (-dm L)) *
          ∫⁻ y in closedBall 0 (C * ‖p.1‖), f y := by
        simpa only [average, f, pushFreq, Pi.neg_apply] using hd
      _ ≤ ENNReal.ofReal (C * ‖p.1‖ ^ (-dm L)) *
          (ENNReal.ofReal (bellC L C) * ∫⁻ y, bell (rad l) y * f y) :=
        mul_le_mul_right (strip_gaussian C (rad l) hC ht p.1 hη f hf) _
      _ ≤ _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoef) _

private noncomputable def undo (X : M → I → ℝ)
    (p : (I → ℝ) × (M → ℝ)) : I ⊕ M → ℝ :=
  Sum.elim (fun i ↦ p.1 i - ∑ a, X a i * p.2 a) p.2

private theorem continuous_undo (X : M → I → ℝ) : Continuous (undo X) := by
  apply continuous_pi
  intro i
  cases i <;> simp only [undo, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

private theorem undo_comp (X : M → I → ℝ) (ξ : I ⊕ M → ℝ) :
    undo X (comp X ξ, fun a ↦ ξ (Sum.inr a)) = ξ := by
  funext i
  cases i <;> simp [undo, comp]

private theorem comp_undo (X : M → I → ℝ) (p : (I → ℝ) × (M → ℝ)) :
    comp X (undo X p) = p.1 := by
  funext i
  simp [undo, comp]

private noncomputable def weight (X : M → I → ℝ) (lam a : ℝ)
    (p : (I → ℝ) × (M → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + ‖undo X p‖) ^ (-lam) * (1 + ‖p.1‖) ^ lam *
    (1 - Real.exp (-Real.pi * (a ^ 2 * nsq p.1))) ^ 2)

private theorem measurable_weight (X : M → I → ℝ) (lam a : ℝ) :
    Measurable (weight X lam a) := by
  have hu := continuous_undo X
  unfold weight nsq
  fun_prop

private theorem reduce_integral (σ : Measure ((I ⊕ L) ⊕ M → ℝ)) [IsFiniteMeasure σ]
    (A : M → I ⊕ L → ℝ) (lam a : ℝ) :
    (∫⁻ Q in closedBall (0 : I → L → ℝ) 1, ∫⁻ ξ : I ⊕ M → ℝ,
      ENNReal.ofReal ((1 + ‖ξ‖) ^ (-lam) * (1 + ‖comp (fstC A) ξ‖) ^ lam *
        (1 - Real.exp (-Real.pi * (a ^ 2 * nsq (comp (fstC A) ξ)))) ^ 2) *
          ‖ft (σ.map (TD (toD A Q))) ξ‖ₑ ^ 2) =
      ∫⁻ p, weight (fstC A) lam a p * average (σ.map (liftMap firstPart A)) p := by
  let ρ := σ.map (liftMap firstPart A)
  have hρ : IsFiniteMeasure ρ := by unfold ρ; infer_instance
  have hw := measurable_weight (fstC A) lam a
  refine Eq.trans ?_ (swap_average ρ _ hw).symm
  apply lintegral_congr
  intro Q
  have hQ : Measurable fun p : (I → ℝ) × (M → ℝ) ↦
      weight (fstC A) lam a p * spectrum ρ (pushFreq Q p.1) p.2 :=
    hw.mul (measurable_push_slice ρ Q)
  refine Eq.trans ?_ (shear_volume (fstC A) _ hQ)
  apply lintegral_congr
  intro ξ
  change _ = weight (fstC A) lam a (comp (fstC A) ξ, fun a ↦ ξ (Sum.inr a)) *
    spectrum ρ (pushFreq Q (comp (fstC A) ξ)) (fun a ↦ ξ (Sum.inr a))
  unfold weight spectrum ρ
  rw [undo_comp, ft_shear]

private noncomputable def coverC (I M : Type*) [Fintype I] [Fintype M]
    (b lam C : ℝ) : ℝ :=
  weightC I M b lam * C * bellC I 1 * bellC M 1

private theorem coverC_pos (b lam C : ℝ) (hb : 0 < b) (hC : 0 < C) :
    0 < coverC I M b lam C := by
  have hw := weightC_pos (I := I) (M := M) b lam hb
  have hi := bellC_pos I 1
  have hm := bellC_pos M 1
  unfold coverC
  positivity

private noncomputable def binTerm (ρ : Measure ((I ⊕ L) ⊕ M → ℝ))
    (K lam κ₀ a : ℝ) (n l : ℕ) (p : (I → ℝ) × (M → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (K * a ^ (2 * κ₀) * rad n ^ (-lam) *
    rad l ^ (lam + 2 * κ₀ - dm L)) * band ρ n l p

private theorem measurable_binTerm (ρ : Measure ((I ⊕ L) ⊕ M → ℝ))
    [IsFiniteMeasure ρ] (K lam κ₀ a : ℝ) (n l : ℕ) :
    Measurable (binTerm ρ K lam κ₀ a n l) :=
  measurable_const.mul (measurable_band ρ n l)

private theorem cover_point (b lam κ₀ : ℝ) (hb : 0 < b) (hlam : 0 < lam)
    (hκ : 0 < κ₀) (hκ1 : κ₀ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ρ : Measure ((I ⊕ L) ⊕ M → ℝ)), IsFiniteMeasure ρ →
      ∀ A ∈ closedBall (0 : M → I ⊕ L → ℝ) b, ∀ a : ℝ, 0 < a →
        ∀ p : (I → ℝ) × (M → ℝ), ∃ l n : ℕ, l ≤ n ∧
          weight (fstC A) lam a p * average ρ p ≤ binTerm ρ K lam κ₀ a n l p := by
  obtain ⟨C, hC, hstrip⟩ := average_bound (I := I) (L := L) (M := M)
  refine ⟨coverC I M b lam C, coverC_pos b lam C hb hC, ?_⟩
  intro ρ hρ A hA a ha p
  let l := level ‖p.1‖
  let n := level (max ‖p.1‖ ‖p.2‖)
  have hln : l ≤ n := level_mono (le_max_left _ _)
  have ht := rad_pos l
  have hs := rad_pos n
  have hη : ‖p.1‖ ≤ rad l := le_level _
  have hζ : ‖p.2‖ ≤ rad n := (le_max_right _ _).trans (le_level _)
  have hmax : rad n ≤ 2 * (1 + max ‖p.1‖ ‖p.2‖) :=
    rad_level_le' ((norm_nonneg _).trans (le_max_left _ _))
  have havg := hstrip ρ hρ p l hη (fun h ↦ rad_level_le h)
  have hw : weight (fstC A) lam a p ≤
      ENNReal.ofReal (weightC I M b lam * a ^ (2 * κ₀) *
        rad n ^ (-lam) * rad l ^ (lam + 2 * κ₀)) := by
    apply ENNReal.ofReal_le_ofReal
    have h := weight_bound b lam κ₀ a (rad n) (rad l) hb hlam hκ hκ1 ha hs
      (one_le_rad l) A hA (undo (fstC A) p)
    rw [comp_undo] at h
    exact h hη hmax
  have h₁ := bell_unit_lower (rad l) ht p.1 hη
  have h₂ := bell_unit_lower (rad n) hs p.2 hζ
  refine ⟨l, n, hln, ?_⟩
  let W := weightC I M b lam * a ^ (2 * κ₀) * rad n ^ (-lam) *
    rad l ^ (lam + 2 * κ₀)
  let D := C * rad l ^ (-dm L)
  have hW : 0 ≤ W := by
    have := weightC_pos (I := I) (M := M) b lam hb
    unfold W
    positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hi := bellC_pos I 1
  have hm := bellC_pos M 1
  calc
    _ ≤ ENNReal.ofReal W * (ENNReal.ofReal D * profile ρ l p) :=
      mul_le_mul' hw havg
    _ ≤ ENNReal.ofReal W * (ENNReal.ofReal D * profile ρ l p) *
        ((ENNReal.ofReal (bellC I 1) * bell (rad l) p.1) *
          (ENNReal.ofReal (bellC M 1) * bell (rad n) p.2)) := by
      apply le_mul_of_one_le_right'
      exact one_le_mul_of_one_le_of_one_le h₁ h₂
    _ = ENNReal.ofReal (W * D * bellC I 1 * bellC M 1) * band ρ n l p := by
      unfold band
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ W * D * bellC I 1),
        ENNReal.ofReal_mul (by positivity : 0 ≤ W * D), ENNReal.ofReal_mul hW]
      ac_rfl
    _ = _ := by
      unfold binTerm W D coverC
      rw [sub_eq_add_neg (lam + 2 * κ₀) (dm L),
        Real.rpow_add ht (lam + 2 * κ₀) (-dm L)]
      congr 2
      ring

private theorem dim_sum (I L : Type*) [Fintype I] [Fintype L] :
    dm (I ⊕ L) = dm I + dm L := by
  simp [dm, Fintype.card_sum]

private theorem factor_identity (K H B a s t lam κ₀ θ ε : ℝ)
    (hs : 0 < s) (ht : 0 < t) :
    (K * a ^ (2 * κ₀) * s ^ (-lam) * t ^ (lam + 2 * κ₀ - dm L)) *
      (H * (t ^ dm (I ⊕ L) * s ^ dm M)) *
      (B * (s⁻¹) ^ (dm M - dm I + θ + ε) * (t⁻¹) ^ (2 * dm I - θ)) =
    K * H * B * a ^ (2 * κ₀) *
      s ^ (-lam + (dm I - θ) - ε) * t ^ (lam + 2 * κ₀ - (dm I - θ)) := by
  rw [Real.inv_rpow hs.le, Real.inv_rpow ht.le,
    ← Real.rpow_neg hs.le, ← Real.rpow_neg ht.le]
  have es : -lam + (dm I - θ) - ε =
      -lam + dm M + -(dm M - dm I + θ + ε) := by ring
  have et : lam + 2 * κ₀ - (dm I - θ) =
      (lam + 2 * κ₀ - dm L) + dm (I ⊕ L) + -(2 * dm I - θ) := by
    rw [dim_sum]
    ring
  rw [es, et, Real.rpow_add hs, Real.rpow_add hs,
    Real.rpow_add ht (lam + 2 * κ₀ - dm L + dm (I ⊕ L)) (-(2 * dm I - θ)),
    Real.rpow_add ht (lam + 2 * κ₀ - dm L) (dm (I ⊕ L))]
  ring

private theorem bin_integral_bound (K B θ ε lam κ₀ a : ℝ)
    (hK : 0 < K) (hB : 0 ≤ B) (ha : 0 < a)
    (σ : Measure ((I ⊕ L) ⊕ M → ℝ)) [IsFiniteMeasure σ]
    (hσ : σ (closedBall 0 (1 / 2))ᶜ = 0) (A : M → I ⊕ L → ℝ)
    (hG : ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ 1 →
        ∫⁻ x, ∫⁻ z, ENNReal.ofReal (Real.exp (-Real.pi * (nsq (PA A (x - z)) / r ^ 2 +
          (∑ i, (x (Sum.inl i) - z (Sum.inl i)) ^ 2) / R ^ 2))) ∂σ ∂σ ≤
          ENNReal.ofReal (B * r ^ (dm M - dm I + θ + ε) * R ^ (2 * dm I - θ)))
    (n l : ℕ) (hln : l ≤ n) :
    (∫⁻ p, binTerm (σ.map (liftMap firstPart A)) K lam κ₀ a n l p) ≤
      ENNReal.ofReal (K * bandC I L * B * a ^ (2 * κ₀) *
        ((2 : ℝ) ^ (-lam + (dm I - θ) - ε)) ^ n *
        ((2 : ℝ) ^ (lam + 2 * κ₀ - (dm I - θ))) ^ l) := by
  have hs := rad_pos n
  have ht := rad_pos l
  have hH := bandC_pos I L
  have hr : (rad n)⁻¹ ≤ (rad l)⁻¹ :=
    (inv_le_inv₀ hs ht).mpr (rad_mono hln)
  have hR : (rad l)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_rad l)
  have hphys : physical σ firstPart A (rad n) (rad l) ≤
      ENNReal.ofReal (B * (rad n)⁻¹ ^ (dm M - dm I + θ + ε) *
        (rad l)⁻¹ ^ (2 * dm I - θ)) := by
    rw [physical_eq]
    exact hG _ _ (inv_pos.mpr hs) hr hR
  have hband := band_integral σ hσ A n l
  unfold binTerm
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (mul_le_mul_right hband _) ?_
  refine le_trans (mul_le_mul_right (mul_le_mul_right hphys _) _) ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), factor_identity K (bandC I L) B a
      (rad n) (rad l) lam κ₀ θ ε hs ht, rad_rpow, rad_rpow]

private theorem geometric_ratio (u : ℝ) (hu : u < 0) :
    0 < (2 : ℝ) ^ u ∧ (2 : ℝ) ^ u < 1 := by
  constructor
  · positivity
  · exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hu

private theorem geometric_sum (u : ℝ) (hu : 0 ≤ u) (hu' : u < 1) :
    (∑' n : ℕ, ENNReal.ofReal (u ^ n)) = ENNReal.ofReal (1 - u)⁻¹ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg hu n)
    (summable_geometric_of_lt_one hu hu'), tsum_geometric_of_lt_one hu hu']

private theorem sum_two_geometric (D u v : ℝ) (hD : 0 ≤ D)
    (hu : 0 ≤ u) (hu' : u < 1) (hv : 0 ≤ v) (hv' : v < 1) :
    (∑' l : ℕ, ∑' d : ℕ, ENNReal.ofReal (D * u ^ (l + d) * v ^ l)) ≤
      ENNReal.ofReal (D * (1 - u)⁻¹ * (1 - v)⁻¹) := by
  have h₁ : 0 < 1 - u := by linarith
  have h₂ : 0 < 1 - v := by linarith
  calc
    _ ≤ ∑' l : ℕ, ∑' d : ℕ, ENNReal.ofReal (D * u ^ d * v ^ l) := by
      apply ENNReal.tsum_le_tsum
      intro l
      apply ENNReal.tsum_le_tsum
      intro d
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hv _)
      apply mul_le_mul_of_nonneg_left _ hD
      rw [pow_add]
      exact mul_le_of_le_one_left (pow_nonneg hu _) (pow_le_one₀ hu hu'.le)
    _ = ∑' l : ℕ,
        (ENNReal.ofReal D * ENNReal.ofReal (1 - u)⁻¹) * ENNReal.ofReal (v ^ l) := by
      apply tsum_congr
      intro l
      simp_rw [ENNReal.ofReal_mul (mul_nonneg hD (pow_nonneg hu _)),
        ENNReal.ofReal_mul hD]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, geometric_sum u hu hu']
    _ = _ := by
      rw [ENNReal.tsum_mul_left, geometric_sum v hv hv',
        ENNReal.ofReal_mul (by positivity : 0 ≤ D * (1 - u)⁻¹), ENNReal.ofReal_mul hD]

private theorem integrate_cover {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ≥0∞) (g : ℕ → ℕ → Ω → ℝ≥0∞)
    (hg : ∀ n l, Measurable (g n l))
    (hcover : ∀ x, ∃ l n : ℕ, l ≤ n ∧ f x ≤ g n l x)
    (D u v : ℝ) (hD : 0 ≤ D) (hu : 0 ≤ u) (hu' : u < 1)
    (hv : 0 ≤ v) (hv' : v < 1)
    (hbound : ∀ n l, l ≤ n →
      (∫⁻ x, g n l x ∂μ) ≤ ENNReal.ofReal (D * u ^ n * v ^ l)) :
    (∫⁻ x, f x ∂μ) ≤ ENNReal.ofReal (D * (1 - u)⁻¹ * (1 - v)⁻¹) := by
  have hpoint : ∀ x, f x ≤ ∑' p : ℕ × ℕ, g (p.1 + p.2) p.1 x := by
    intro x
    obtain ⟨l, n, hln, h⟩ := hcover x
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hln
    exact h.trans (ENNReal.le_tsum
      (f := fun p : ℕ × ℕ ↦ g (p.1 + p.2) p.1 x) (l, d))
  calc
    _ ≤ ∫⁻ x, ∑' p : ℕ × ℕ, g (p.1 + p.2) p.1 x ∂μ :=
      lintegral_mono hpoint
    _ = ∑' p : ℕ × ℕ, ∫⁻ x, g (p.1 + p.2) p.1 x ∂μ := by
      rw [lintegral_tsum]
      exact fun p ↦ (hg _ _).aemeasurable
    _ = ∑' l : ℕ, ∑' d : ℕ, ∫⁻ x, g (l + d) l x ∂μ := by
      exact ENNReal.tsum_prod'
        (f := fun p : ℕ × ℕ ↦ ∫⁻ x, g (p.1 + p.2) p.1 x ∂μ)
    _ ≤ ∑' l : ℕ, ∑' d : ℕ, ENNReal.ofReal (D * u ^ (l + d) * v ^ l) := by
      apply ENNReal.tsum_le_tsum
      intro l
      apply ENNReal.tsum_le_tsum
      intro d
      exact hbound _ _ (Nat.le_add_right l d)
    _ ≤ _ := sum_two_geometric D u v hD hu hu' hv hv'

theorem trans_bins (b B θ ε lam κ₀ : ℝ) (hb : 0 < b) (hB : 0 ≤ B) (h0 : 0 ≤ θ) (h2 : θ < dm I)
    (hε : 0 < ε) (hlam : 0 < lam) (hlam1 : dm I - θ - ε < lam) (hκ : 0 < κ₀) (hκ1 : κ₀ ≤ 1)
    (hlam2 : lam + 2 * κ₀ < dm I - θ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ σ : Measure ((I ⊕ L) ⊕ M → ℝ), IsFiniteMeasure σ →
      σ (closedBall 0 (1 / 2))ᶜ = 0 → ∀ A ∈ closedBall (0 : M → I ⊕ L → ℝ) b,
      (∀ r R : ℝ, 0 < r → r ≤ R → R ≤ 1 →
        ∫⁻ x, ∫⁻ z, ENNReal.ofReal (Real.exp (-Real.pi * (nsq (PA A (x - z)) / r ^ 2 +
          (∑ i, (x (Sum.inl i) - z (Sum.inl i)) ^ 2) / R ^ 2))) ∂σ ∂σ ≤
          ENNReal.ofReal (B * r ^ (dm M - dm I + θ + ε) * R ^ (2 * dm I - θ))) →
      ∀ a : ℝ, 0 < a → a ≤ 1 →
        ∫⁻ Q in closedBall (0 : I → L → ℝ) 1, ∫⁻ ξ : I ⊕ M → ℝ,
          ENNReal.ofReal ((1 + ‖ξ‖) ^ (-lam) * (1 + ‖comp (fstC A) ξ‖) ^ lam *
            (1 - Real.exp (-Real.pi * (a ^ 2 * nsq (comp (fstC A) ξ)))) ^ 2) *
              ‖ft (σ.map (TD (toD A Q))) ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (C₂ * a ^ (2 * κ₀)) := by
  obtain ⟨K, hK, hcover⟩ := cover_point (I := I) (L := L) (M := M)
    b lam κ₀ hb hlam hκ hκ1
  let u := (2 : ℝ) ^ (-lam + (dm I - θ) - ε)
  let v := (2 : ℝ) ^ (lam + 2 * κ₀ - (dm I - θ))
  have hu : 0 < u ∧ u < 1 := geometric_ratio _ (by linarith)
  have hv : 0 < v ∧ v < 1 := geometric_ratio _ (by linarith)
  have hH := bandC_pos I L
  have h₁ : 0 < 1 - u := by linarith [hu.2]
  have h₂ : 0 < 1 - v := by linarith [hv.2]
  let C := K * bandC I L * B * (1 - u)⁻¹ * (1 - v)⁻¹
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨1 + C, by linarith, ?_⟩
  intro σ hfin hσ A hA hG a ha ha1
  letI : IsFiniteMeasure σ := hfin
  let ρ := σ.map (liftMap firstPart A)
  have hρ : IsFiniteMeasure ρ := by unfold ρ; infer_instance
  rw [reduce_integral σ A lam a]
  have hbound : ∀ n l : ℕ, l ≤ n →
      (∫⁻ p, binTerm ρ K lam κ₀ a n l p) ≤
        ENNReal.ofReal (K * bandC I L * B * a ^ (2 * κ₀) * u ^ n * v ^ l) := by
    intro n l hln
    exact bin_integral_bound K B θ ε lam κ₀ a hK hB ha σ hσ A hG n l hln
  have h := integrate_cover volume
    (fun p ↦ weight (fstC A) lam a p * average ρ p)
    (binTerm ρ K lam κ₀ a)
    (measurable_binTerm ρ K lam κ₀ a)
    (hcover ρ hρ A hA a ha)
    (K * bandC I L * B * a ^ (2 * κ₀)) u v
    (by positivity) hu.1.le hu.2 hv.1.le hv.2 hbound
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ = C * a ^ (2 * κ₀) := by unfold C; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end NullSec
