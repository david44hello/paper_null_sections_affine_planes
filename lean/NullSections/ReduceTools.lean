-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.SliceGood
public import NullSections.Strip

/-!
# Projection along a random subspace of the plane

A random projection moves a fixed vector close to zero with small probability, so it keeps energies.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ J L M : Type*} [Fintype ι] [Fintype κ] [Fintype J] [Fintype L] [Fintype M]

private theorem lintegral_flip (F : (L → J → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ Q : J → L → ℝ, F (fun l j ↦ Q j l) = ∫⁻ D, F D := by
  let G : (L × J → ℝ) → ℝ≥0∞ := fun p ↦ F (fun l j ↦ p (l, j))
  have hc : Continuous fun p : L × J → ℝ ↦ fun (l : L) (j : J) ↦ p (l, j) := by fun_prop
  have hG : Measurable G := hF.comp hc.measurable
  have hc' : Continuous fun q : J × L → ℝ ↦ fun p : L × J ↦ q (p.2, p.1) := by fun_prop
  have h1 := (mp_unc (M := L) (L := J)).lintegral_comp hG
  have h2 := (mp_unc (M := J) (L := L)).lintegral_comp (hG.comp hc'.measurable)
  have h3 := (volume_measurePreserving_piCongrLeft (fun _ : L × J ↦ ℝ)
    (Equiv.prodComm J L)).lintegral_comp hG
  have h4 : ∀ q : J × L → ℝ, MeasurableEquiv.piCongrLeft (fun _ : L × J ↦ ℝ) (Equiv.prodComm J L) q =
      fun p ↦ q (p.2, p.1) := fun q ↦ by
    funext p
    obtain ⟨l, j⟩ := p
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : L × J ↦ ℝ) (Equiv.prodComm J L) q
      (j, l)
  simp only [h4] at h3
  exact h2.trans (h3.trans h1.symm)

/-- The integral over the images of a fixed vector under the matrices of a box. -/
private theorem lintegral_row_le : ∃ C : ℝ, 0 < C ∧ ∀ ξ : L → ℝ, ξ ≠ 0 → ∀ Ψ : (J → ℝ) → ℝ≥0∞,
    Measurable Ψ → ∫⁻ Q in closedBall (0 : J → L → ℝ) 1, Ψ (fun j ↦ ∑ l, Q j l * ξ l) ≤
      ENNReal.ofReal (C * ‖ξ‖ ^ (-dm J)) * ∫⁻ y, Ψ y := by
  obtain ⟨C, hC, h⟩ := lintegral_dot_le (ι := L) (L := J) 1 one_pos
  refine ⟨C, hC, fun ξ hξ Ψ hΨ ↦ ?_⟩
  let F : (L → J → ℝ) → ℝ≥0∞ :=
    (closedBall (0 : L → J → ℝ) 1).indicator fun D ↦ Ψ (fun j ↦ ∑ l, D l j * ξ l)
  have hd : Continuous fun D : L → J → ℝ ↦ fun j : J ↦ ∑ l, D l j * ξ l := by fun_prop
  have hF : Measurable F := (hΨ.comp hd.measurable).indicator isClosed_closedBall.measurableSet
  have hmem : ∀ Q : J → L → ℝ, (fun l j ↦ Q j l) ∈ closedBall (0 : L → J → ℝ) 1 ↔
      Q ∈ closedBall (0 : J → L → ℝ) 1 := by
    intro Q
    simp only [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact ⟨fun hQ j l ↦ hQ l j, fun hQ l j ↦ hQ j l⟩
  have h1 : ∫⁻ Q in closedBall (0 : J → L → ℝ) 1, Ψ (fun j ↦ ∑ l, Q j l * ξ l) = ∫⁻ D, F D := by
    rw [← lintegral_flip F hF, ← lintegral_indicator isClosed_closedBall.measurableSet]
    refine lintegral_congr fun Q ↦ ?_
    by_cases hQ : Q ∈ closedBall (0 : J → L → ℝ) 1
    · rw [indicator_of_mem hQ, show F (fun l j ↦ Q j l) = _ from indicator_of_mem ((hmem Q).2 hQ) _]
    · rw [indicator_of_notMem hQ,
        show F (fun l j ↦ Q j l) = _ from indicator_of_notMem (fun h ↦ hQ ((hmem Q).1 h)) _]
  rw [h1, lintegral_indicator isClosed_closedBall.measurableSet]
  exact (h ξ hξ Ψ hΨ).trans (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)

private theorem sum_bound (c x : L → ℝ) (B : ℝ) (hc : ∀ l, |c l| ≤ B) :
    |∑ l, c l * x l| ≤ dm L * (B * ‖x‖) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ l ∈ Finset.univ, |c l * x l| ≤ B * ‖x‖ := fun l _ ↦ by
    rw [abs_mul]
    have h1 := norm_le_pi_norm x l
    rw [Real.norm_eq_abs] at h1
    have h2 := hc l
    have h3 := abs_nonneg (c l)
    gcongr
    exact h3.trans h2
  simpa [dm] using Finset.sum_le_card_nsmul Finset.univ _ _ h

private theorem entry_le (Q : J → L → ℝ) (B : ℝ) (hQ : Q ∈ closedBall (0 : J → L → ℝ) B) (j : J)
    (l : L) : |Q j l| ≤ B := by
  rw [mem_closedBall_zero_iff] at hQ
  exact ((norm_le_pi_norm (Q j) l).trans (norm_le_pi_norm Q j)).trans hQ

/-- A vector with small projection is controlled by its last coordinates. -/
private theorem norm_le_of_small (b : ℝ) (hb : 0 < b) {A : M → J ⊕ L → ℝ}
    (hA : A ∈ closedBall (0 : M → J ⊕ L → ℝ) b) {Q : J → L → ℝ}
    (hQ : Q ∈ closedBall (0 : J → L → ℝ) 1) (z : (J ⊕ L) ⊕ M → ℝ) (t : ℝ)
    (h : ‖TD (toD A Q) z‖ ≤ t) :
    ‖z‖ ≤ t + (1 + dm L * (1 + b + dm J * b)) * ‖fun l ↦ z (Sum.inl (Sum.inr l))‖ := by
  set x : L → ℝ := fun l ↦ z (Sum.inl (Sum.inr l)) with hx
  have hL : 0 ≤ dm L := Nat.cast_nonneg _
  have hJ : 0 ≤ dm J := Nat.cast_nonneg _
  have ht : 0 ≤ t := (norm_nonneg _).trans h
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
  have hent : ∀ i, |TD (toD A Q) z i| ≤ t := fun i ↦ (norm_le_pi_norm _ i).trans h
  have e1 : 0 ≤ dm L * (b * ‖x‖) := by positivity
  have e2 : 0 ≤ dm L * (dm J * b * ‖x‖) := by positivity
  have e3 : 0 ≤ dm L * (1 * ‖x‖) := by positivity
  have hgoal : (1 + dm L * (1 + b + dm J * b)) * ‖x‖ =
      ‖x‖ + dm L * (1 * ‖x‖) + dm L * (b * ‖x‖) + dm L * (dm J * b * ‖x‖) := by ring
  rw [hgoal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  rw [Real.norm_eq_abs]
  rcases i with (j | l) | a
  · have h1 := hent (Sum.inl j)
    simp only [TD, toD, Sum.elim_inl] at h1
    have h2 := sum_bound (Q j) x 1 fun l ↦ entry_le Q 1 hQ j l
    have h3 := abs_add_le (z (Sum.inl (Sum.inl j)) - ∑ l, Q j l * x l) (∑ l, Q j l * x l)
    rw [sub_add_cancel] at h3
    linarith
  · have h1 := norm_le_pi_norm x l
    rw [Real.norm_eq_abs] at h1
    change |x l| ≤ _
    linarith
  · have h1 := hent (Sum.inr a)
    simp only [TD, toD, Sum.elim_inr] at h1
    have hs : ∀ l, |shB A Q a l| ≤ b + dm J * b := fun l ↦ by
      have h4 := entry_le A b hA a (Sum.inr l)
      have h5 : |∑ i, A a (Sum.inl i) * Q i l| ≤ dm J * (b * 1) := by
        refine (sum_bound (fun i ↦ A a (Sum.inl i)) (fun i ↦ Q i l) b
          fun i ↦ entry_le A b hA a (Sum.inl i)).trans ?_
        gcongr
        exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ entry_le Q 1 hQ i l
      rw [mul_one] at h5
      exact (abs_add_le _ _).trans (add_le_add h4 h5)
    have h2 := sum_bound (shB A Q a) x (b + dm J * b) hs
    have h3 := abs_add_le (z (Sum.inr a) - ∑ l, shB A Q a l * x l) (∑ l, shB A Q a l * x l)
    rw [sub_add_cancel] at h3
    have h6 : dm L * ((b + dm J * b) * ‖x‖) = dm L * (b * ‖x‖) + dm L * (dm J * b * ‖x‖) := by ring
    linarith

/-- A random projection of a fixed vector is small with small probability. -/
private theorem proj_volume (b s₂ : ℝ) (hb : 0 < b) (h0 : 0 < s₂) (h1 : s₂ ≤ dm J) :
    ∃ C : ℝ, 0 < C ∧ ∀ A ∈ closedBall (0 : M → J ⊕ L → ℝ) b, ∀ z : (J ⊕ L) ⊕ M → ℝ, 0 < ‖z‖ →
      ∀ t : ℝ, 0 < t → (volume.restrict (closedBall (0 : J → L → ℝ) 1)) {Q | ‖TD (toD A Q) z‖ ≤ t} ≤
        ENNReal.ofReal (C * (t / ‖z‖) ^ s₂) := by
  obtain ⟨C₁, hC₁, hrow⟩ := lintegral_row_le (J := J) (L := L)
  have hL : 0 ≤ dm L := Nat.cast_nonneg _
  have hJ : 0 ≤ dm J := Nat.cast_nonneg _
  set c₂ : ℝ := 1 + dm L * (1 + b + dm J * b) with hc₂
  have hc0 : 0 < c₂ := by positivity
  set V : ℝ := (volume (closedBall (0 : J → L → ℝ) 1)).toReal with hV
  have hVt : volume (closedBall (0 : J → L → ℝ) 1) ≠ ∞ := measure_closedBall_lt_top.ne
  refine ⟨(V + 1) * 2 ^ s₂ + C₁ * (4 * c₂) ^ dm J, by positivity, fun A hA z hz t ht ↦ ?_⟩
  have hq : 0 < t / ‖z‖ := by positivity
  rcases le_or_gt ‖z‖ (2 * t) with h2 | h2
  · refine (measure_mono (subset_univ _)).trans ?_
    rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal hVt]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : 1 ≤ (2 * (t / ‖z‖)) ^ s₂ := by
      refine Real.one_le_rpow ?_ h0.le
      rw [← mul_div_assoc, le_div_iff₀ hz]; linarith
    rw [Real.mul_rpow two_pos.le hq.le] at h3
    have h4 : 0 ≤ C₁ * (4 * c₂) ^ dm J * (t / ‖z‖) ^ s₂ := by positivity
    have h5 : V + 1 ≤ (V + 1) * (2 ^ s₂ * (t / ‖z‖) ^ s₂) :=
      le_mul_of_one_le_right (by positivity) h3
    calc V ≤ (V + 1) * (2 ^ s₂ * (t / ‖z‖) ^ s₂) + C₁ * (4 * c₂) ^ dm J * (t / ‖z‖) ^ s₂ := by
          linarith
      _ = _ := by ring
  · set x : L → ℝ := fun l ↦ z (Sum.inl (Sum.inr l)) with hx
    have hcl : IsClosed {Q : J → L → ℝ | ‖TD (toD A Q) z‖ ≤ t} :=
      isClosed_le ((continuous_TD₂.comp ((continuous_toD.comp
        (Continuous.prodMk_right A)).prodMk continuous_const)).norm) continuous_const
    rw [Measure.restrict_apply hcl.measurableSet]
    rcases eq_empty_or_nonempty ({Q : J → L → ℝ | ‖TD (toD A Q) z‖ ≤ t} ∩ closedBall 0 1) with
      he | ⟨Q₀, hQ₀, hQ₁⟩
    · rw [he, measure_empty]; exact bot_le
    have h3 : ‖z‖ ≤ t + c₂ * ‖x‖ := norm_le_of_small b hb hA hQ₁ z t hQ₀
    have h4 : ‖z‖ ≤ 2 * c₂ * ‖x‖ := by linarith
    have hx0 : 0 < ‖x‖ := by
      by_contra h
      have : ‖x‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
      rw [this, mul_zero] at h4
      linarith
    let Ψ : (J → ℝ) → ℝ≥0∞ :=
      (closedBall (fun j ↦ z (Sum.inl (Sum.inl j))) t).indicator 1
    have hΨ : Measurable Ψ := measurable_one.indicator isClosed_closedBall.measurableSet
    have h5 : volume ({Q : J → L → ℝ | ‖TD (toD A Q) z‖ ≤ t} ∩ closedBall 0 1) ≤
        ∫⁻ Q in closedBall (0 : J → L → ℝ) 1, Ψ (fun j ↦ ∑ l, Q j l * x l) := by
      rw [← Measure.restrict_apply hcl.measurableSet, ← lintegral_indicator_one hcl.measurableSet]
      refine lintegral_mono fun Q ↦ ?_
      by_cases hQ : Q ∈ {Q : J → L → ℝ | ‖TD (toD A Q) z‖ ≤ t}
      · rw [indicator_of_mem hQ]
        have h6 : (fun j ↦ ∑ l, Q j l * x l) ∈ closedBall (fun j ↦ z (Sum.inl (Sum.inl j))) t := by
          rw [mem_closedBall, dist_comm, dist_eq_norm]
          refine (pi_norm_le_iff_of_nonneg ht.le).2 fun j ↦ ?_
          exact (norm_le_pi_norm (TD (toD A Q) z) (Sum.inl j)).trans hQ
        simp only [Ψ]
        rw [indicator_of_mem h6]
        rfl
      · rw [indicator_of_notMem hQ]; exact bot_le
    have hx1 : x ≠ 0 := norm_pos_iff.1 hx0
    refine (h5.trans (hrow x hx1 Ψ hΨ)).trans ?_
    rw [lintegral_indicator_one isClosed_closedBall.measurableSet, Real.volume_pi_closedBall _ ht.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : C₁ * ‖x‖ ^ (-dm J) * (2 * t) ^ Fintype.card J = C₁ * (2 * t / ‖x‖) ^ dm J := by
      rw [Real.div_rpow (by positivity) hx0.le, Real.rpow_neg hx0.le, ← Real.rpow_natCast (2 * t)]
      ring
    have e2 : 2 * t / ‖x‖ ≤ 4 * c₂ * (t / ‖z‖) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hx0 hz]
      nlinarith
    have e3 : (t / ‖z‖) ^ dm J ≤ (t / ‖z‖) ^ s₂ := by
      refine Real.rpow_le_rpow_of_exponent_ge hq ?_ h1
      rw [div_le_one hz]; linarith
    have e4 : 0 ≤ (V + 1) * 2 ^ s₂ * (t / ‖z‖) ^ s₂ := by positivity
    rw [e1]
    calc C₁ * (2 * t / ‖x‖) ^ dm J ≤ C₁ * (4 * c₂ * (t / ‖z‖)) ^ dm J := by gcongr
      _ = C₁ * (4 * c₂) ^ dm J * (t / ‖z‖) ^ dm J := by
          rw [Real.mul_rpow (by positivity) hq.le]; ring
      _ ≤ C₁ * (4 * c₂) ^ dm J * (t / ‖z‖) ^ s₂ := by gcongr
      _ ≤ _ := by rw [add_mul]; linarith

/-- A dyadic majorant of `r⁻ˢ`, infinite at zero. -/
private noncomputable def phi (s₂ r : ℝ) : ℝ≥0∞ :=
  1 + ∑' i : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((i + 1 : ℝ) * s₂)) *
    {x : ℝ | x ≤ (2 : ℝ)⁻¹ ^ i}.indicator 1 r

private theorem phi_zero (s₂ : ℝ) (h0 : 0 < s₂) : phi s₂ 0 = ∞ := by
  have h1 : ∑' _ : ℕ, (1 : ℝ≥0∞) ≤ ∑' i : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((i + 1 : ℝ) * s₂)) *
      {x : ℝ | x ≤ (2 : ℝ)⁻¹ ^ i}.indicator 1 0 := by
    refine ENNReal.tsum_le_tsum fun i ↦ ?_
    have h2 : (0 : ℝ) ∈ {x : ℝ | x ≤ (2 : ℝ)⁻¹ ^ i} := by
      change (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ i; positivity
    rw [indicator_of_mem h2, Pi.one_apply, mul_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow one_le_two (by positivity))
  rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero, top_le_iff] at h1
  rw [phi, h1, add_top]

private theorem le_phi (s₂ r : ℝ) (h0 : 0 < s₂) (hr : 0 < r) :
    ENNReal.ofReal (r ^ (-s₂)) ≤ phi s₂ r := by
  rcases le_or_gt r 1 with h | h
  · obtain ⟨i, hi1, hi2⟩ := exists_nat_pow_near_of_lt_one hr h (y := (2 : ℝ)⁻¹) (by norm_num)
      (by norm_num)
    refine le_trans ?_ (le_add_of_nonneg_left bot_le)
    refine le_trans ?_ (ENNReal.le_tsum i)
    rw [indicator_of_mem (show r ∈ {x : ℝ | x ≤ (2 : ℝ)⁻¹ ^ i} from hi2), Pi.one_apply, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (2 : ℝ) ^ ((i + 1 : ℝ) * s₂) = ((2 : ℝ)⁻¹ ^ (i + 1)) ^ (-s₂) := by
      rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
        ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      push_cast; rfl
    rw [e]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hi1.le (by linarith)
  · refine le_trans ?_ (le_add_of_nonneg_right bot_le)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos h.le (by linarith))

/-- The potential of a measure with a ball bound is bounded. -/
private theorem phi_int (s₁ s₂ Cσ : ℝ) (hCσ : 0 ≤ Cσ) (h12 : s₂ < s₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : Measure (ι → ℝ), α univ ≤ 1 → Growth α s₁ Cσ → ∀ x : ι → ℝ,
      ∫⁻ z, phi s₂ ‖x - z‖ ∂α ≤ ENNReal.ofReal C := by
  set r : ℝ := (2 : ℝ) ^ (s₂ - s₁) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hsum := (summable_geometric_of_lt_one hr0.le hr1).mul_left (2 ^ s₂ * Cσ)
  have hS : 0 ≤ ∑' i : ℕ, 2 ^ s₂ * Cσ * r ^ i := tsum_nonneg fun i ↦ by positivity
  refine ⟨1 + ∑' i : ℕ, 2 ^ s₂ * Cσ * r ^ i, by linarith, fun α hα hg x ↦ ?_⟩
  have hn : Measurable fun z : ι → ℝ ↦ ‖x - z‖ := by fun_prop
  have hset : ∀ i : ℕ, MeasurableSet {z : ι → ℝ | ‖x - z‖ ≤ (2 : ℝ)⁻¹ ^ i} := fun i ↦
    measurableSet_le hn measurable_const
  have hm : ∀ i : ℕ, Measurable fun z : ι → ℝ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((i + 1 : ℝ) * s₂)) *
      {x : ℝ | x ≤ (2 : ℝ)⁻¹ ^ i}.indicator (1 : ℝ → ℝ≥0∞) ‖x - z‖ := fun i ↦
    ((measurable_one.indicator (measurableSet_le measurable_id measurable_const)).comp hn).const_mul _
  unfold phi
  rw [lintegral_add_left measurable_const, lintegral_const, one_mul,
    lintegral_tsum fun i ↦ (hm i).aemeasurable, ENNReal.ofReal_add zero_le_one hS,
    ENNReal.ofReal_one, ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity) hsum]
  refine add_le_add hα (ENNReal.tsum_le_tsum fun i ↦ ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h1 : ∫⁻ z, {x : ℝ | x ≤ (2 : ℝ)⁻¹ ^ i}.indicator (1 : ℝ → ℝ≥0∞) ‖x - z‖ ∂α =
      α {z | ‖x - z‖ ≤ (2 : ℝ)⁻¹ ^ i} := by
    rw [← lintegral_indicator_one (hset i)]
    rfl
  have h2 : {z : ι → ℝ | ‖x - z‖ ≤ (2 : ℝ)⁻¹ ^ i} = closedBall x ((2 : ℝ)⁻¹ ^ i) := by
    ext z
    rw [mem_closedBall, dist_comm, dist_eq_norm]; rfl
  rw [h1, h2]
  refine (mul_le_mul_right (hg x _ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))) _).trans
    ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have e1 : ((2 : ℝ)⁻¹ ^ i) ^ s₁ = (2 : ℝ) ^ (-(i * s₁)) := by
    rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_neg two_pos.le]
  have e2 : r ^ i = (2 : ℝ) ^ ((s₂ - s₁) * i) := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  have e3 : (2 : ℝ) ^ ((i + 1 : ℝ) * s₂) * 2 ^ (-(i * s₁)) = 2 ^ s₂ * 2 ^ ((s₂ - s₁) * i) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1; ring
  rw [e1, e2]
  linear_combination Cσ * e3

theorem measurable_near (t : ℝ) (α : Measure ((J ⊕ L) ⊕ M → ℝ)) [SFinite α] :
    Measurable fun q : (J ⊕ M → L → ℝ) × ((J ⊕ L) ⊕ M → ℝ) ↦ α {z | ‖TD q.1 (q.2 - z)‖ ≤ t} := by
  have hc : IsClosed {r : ((J ⊕ M → L → ℝ) × ((J ⊕ L) ⊕ M → ℝ)) × ((J ⊕ L) ⊕ M → ℝ) |
      ‖TD r.1.1 (r.1.2 - r.2)‖ ≤ t} :=
    isClosed_le (continuous_TD₂.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).sub continuous_snd))).norm continuous_const
  exact measurable_measure_prodMk_left hc.measurableSet

/-- Tonelli's theorem for a set of triples. -/
private theorem triple_le {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] (μ : Measure Y)
    (α : Measure Z) [SFinite μ] [SFinite α] (S : Set (Y × Z × Z)) (hS : MeasurableSet S)
    (G : Z → Z → ℝ≥0∞) (h : ∀ x z, μ {q | (q, x, z) ∈ S} ≤ G x z) :
    ∫⁻ q, ∫⁻ x, α {z | (q, x, z) ∈ S} ∂α ∂μ ≤ ∫⁻ z, ∫⁻ x, G x z ∂α ∂α := by
  let F : Y → Z → Z → ℝ≥0∞ := fun q x z ↦ S.indicator 1 (q, x, z)
  have hF : Measurable fun p : Y × Z × Z ↦ F p.1 p.2.1 p.2.2 := measurable_one.indicator hS
  have h2 : ∀ q x, α {z | (q, x, z) ∈ S} = ∫⁻ z, F q x z ∂α := fun q x ↦ by
    have h3 : MeasurableSet {z | (q, x, z) ∈ S} :=
      (measurable_prodMk_left.comp measurable_prodMk_left) hS
    rw [← lintegral_indicator_one h3]
    rfl
  simp only [h2]
  rw [lintegral_swap3 _ _ _ F hF]
  refine lintegral_mono fun z ↦ lintegral_mono fun x ↦ ?_
  have h4 : MeasurableSet {q | (q, x, z) ∈ S} := (measurable_id.prodMk measurable_const) hS
  have h5 : ∫⁻ q, F q x z ∂μ = μ {q | (q, x, z) ∈ S} := by
    rw [← lintegral_indicator_one h4]
    rfl
  rw [h5]
  exact h x z

/-- The energy of a projection at one scale, averaged over the projections. -/
theorem proj_energy (b s₁ s₂ Cσ : ℝ) (hb : 0 < b) (hCσ : 0 ≤ Cσ) (h0 : 0 < s₂) (h1 : s₂ ≤ dm J)
    (h12 : s₂ < s₁) : ∃ C : ℝ, 0 < C ∧ ∀ A ∈ closedBall (0 : M → J ⊕ L → ℝ) b,
      ∀ α : Measure ((J ⊕ L) ⊕ M → ℝ), α univ ≤ 1 → Growth α s₁ Cσ → ∀ t : ℝ, 0 < t →
        ∫⁻ Q in closedBall (0 : J → L → ℝ) 1, ∫⁻ x, α {z | ‖TD (toD A Q) (x - z)‖ ≤ t} ∂α ≤
          ENNReal.ofReal (C * t ^ s₂) := by
  obtain ⟨C₁, hC₁, hvol⟩ := proj_volume (J := J) (L := L) (M := M) b s₂ hb h0 h1
  obtain ⟨C₂, hC₂, hphi⟩ := phi_int (ι := (J ⊕ L) ⊕ M) s₁ s₂ Cσ hCσ h12
  refine ⟨C₁ * C₂, by positivity, fun A hA α hα hg t ht ↦ ?_⟩
  have hαf : IsFiniteMeasure α := ⟨hα.trans_lt ENNReal.one_lt_top⟩
  let S : Set ((J → L → ℝ) × ((J ⊕ L) ⊕ M → ℝ) × ((J ⊕ L) ⊕ M → ℝ)) :=
    {p | ‖TD (toD A p.1) (p.2.1 - p.2.2)‖ ≤ t}
  have hS : MeasurableSet S := by
    refine IsClosed.measurableSet (isClosed_le (continuous_TD₂.comp
      ((continuous_toD.comp (continuous_const.prodMk continuous_fst)).prodMk
        ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)))).norm
      continuous_const)
  have h3 : ∀ x z : (J ⊕ L) ⊕ M → ℝ,
      (volume.restrict (closedBall (0 : J → L → ℝ) 1)) {Q | (Q, x, z) ∈ S} ≤
        ENNReal.ofReal (C₁ * t ^ s₂) * phi s₂ ‖x - z‖ := by
    intro x z
    rcases (norm_nonneg (x - z)).eq_or_lt with h | h
    · rw [← h, phi_zero s₂ h0, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
      exact le_top
    · refine (hvol A hA (x - z) h t ht).trans ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_right (le_phi s₂ _ h0 h) _)
      rw [← ENNReal.ofReal_mul (by positivity), Real.div_rpow ht.le h.le, Real.rpow_neg h.le]
      congr 1; ring
  calc _ ≤ ∫⁻ z, ∫⁻ x, ENNReal.ofReal (C₁ * t ^ s₂) * phi s₂ ‖x - z‖ ∂α ∂α :=
        triple_le _ α S hS _ h3
    _ ≤ ∫⁻ _, ENNReal.ofReal (C₁ * t ^ s₂) * ENNReal.ofReal C₂ ∂α := by
        refine lintegral_mono fun z ↦ ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul_right ?_ _
        have h6 := hphi α hα hg z
        simpa only [norm_sub_rev] using h6
    _ ≤ ENNReal.ofReal (C₁ * t ^ s₂) * ENNReal.ofReal C₂ := by
        rw [lintegral_const]
        exact mul_le_of_le_one_right bot_le hα
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- The sum over the dyadic scales that controls the growth of a projection. -/
noncomputable def wsum (s : ℝ) (D : J ⊕ M → L → ℝ) (α : Measure ((J ⊕ L) ⊕ M → ℝ))
    (x : (J ⊕ L) ⊕ M → ℝ) : ℝ≥0∞ :=
  ∑' i : ℕ, ENNReal.ofReal (((2 : ℝ) ^ i) ^ s) * α {z | ‖TD D (x - z)‖ ≤ (2 : ℝ)⁻¹ ^ i}

/-- On the points with a small sum the projection has a ball bound. -/
theorem growth_trunc (s : ℝ) (hs : 0 < s) (D : J ⊕ M → L → ℝ) (α : Measure ((J ⊕ L) ⊕ M → ℝ))
    (hα : α univ ≤ 1) (N : ℕ) :
    Growth ((α.restrict {x | wsum s D α x ≤ N}).map (TD D)) s (4 ^ s * (N + 1)) := by
  intro y u hu hu1
  have hT := (continuous_TD D).measurable
  rw [Measure.map_apply hT isClosed_closedBall.measurableSet,
    Measure.restrict_apply (hT isClosed_closedBall.measurableSet)]
  rcases eq_empty_or_nonempty (TD D ⁻¹' closedBall y u ∩ {x | wsum s D α x ≤ N}) with
    he | ⟨x₀, hx₀, hx₁⟩
  · rw [he, measure_empty]; exact bot_le
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hsub : TD D ⁻¹' closedBall y u ∩ {x | wsum s D α x ≤ N} ⊆
      {z | ‖TD D (x₀ - z)‖ ≤ 2 * u} := by
    rintro z ⟨hz, -⟩
    change ‖TD D (x₀ - z)‖ ≤ 2 * u
    have h1 : ‖TD D x₀ - y‖ ≤ u := by rw [← dist_eq_norm]; exact hx₀
    have h2 : ‖TD D z - y‖ ≤ u := by rw [← dist_eq_norm]; exact hz
    rw [TD_sub, show TD D x₀ - TD D z = (TD D x₀ - y) - (TD D z - y) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have h4u : (4 * u) ^ s = 4 ^ s * u ^ s := Real.mul_rpow (by norm_num) hu.le
  have hus : 0 < u ^ s := by positivity
  rcases le_or_gt (2 * u) 1 with h | h
  · obtain ⟨i, hi1, hi2⟩ := exists_nat_pow_near_of_lt_one (show 0 < 2 * u by linarith) h
      (y := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
    have hm : ENNReal.ofReal (((2 : ℝ) ^ i) ^ s) * α {z | ‖TD D (x₀ - z)‖ ≤ (2 : ℝ)⁻¹ ^ i} ≤ N :=
      (ENNReal.le_tsum i).trans hx₁
    have h5 : α (TD D ⁻¹' closedBall y u ∩ {x | wsum s D α x ≤ N}) ≤
        α {z | ‖TD D (x₀ - z)‖ ≤ (2 : ℝ)⁻¹ ^ i} :=
      measure_mono (hsub.trans fun z hz ↦ le_trans hz hi2)
    have h6 : ENNReal.ofReal (((2 : ℝ)⁻¹ ^ i) ^ s) * ENNReal.ofReal (((2 : ℝ) ^ i) ^ s) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity),
        ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, Real.one_rpow, ENNReal.ofReal_one]
    refine h5.trans ?_
    calc α {z | ‖TD D (x₀ - z)‖ ≤ (2 : ℝ)⁻¹ ^ i} = ENNReal.ofReal (((2 : ℝ)⁻¹ ^ i) ^ s) *
          (ENNReal.ofReal (((2 : ℝ) ^ i) ^ s) * α {z | ‖TD D (x₀ - z)‖ ≤ (2 : ℝ)⁻¹ ^ i}) := by
          rw [← mul_assoc, h6, one_mul]
      _ ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ i) ^ s) * ENNReal.ofReal N := by
          rw [ENNReal.ofReal_natCast]
          exact mul_le_mul_right hm _
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h7 : ((2 : ℝ)⁻¹ ^ i) ^ s ≤ (4 * u) ^ s := by
            refine Real.rpow_le_rpow (by positivity) ?_ hs.le
            rw [pow_succ] at hi1
            linarith
          rw [h4u] at h7
          calc _ ≤ 4 ^ s * u ^ s * N := by gcongr
            _ ≤ 4 ^ s * u ^ s * (N + 1) := by gcongr; linarith
            _ = _ := by ring
  · refine ((measure_mono (subset_univ _)).trans hα).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h8 : 1 ≤ (4 * u) ^ s := Real.one_le_rpow (by linarith) hs.le
    rw [h4u] at h8
    calc (1 : ℝ) ≤ 4 ^ s * u ^ s * 1 := by rw [mul_one]; exact h8
      _ ≤ 4 ^ s * u ^ s * (N + 1) := by gcongr; linarith
      _ = _ := by ring

private noncomputable def tdLin (D : J ⊕ M → L → ℝ) :
    ((J ⊕ L) ⊕ M → ℝ) →ₗ[ℝ] (J ⊕ M → ℝ) where
  toFun z := TD D z
  map_add' x y := by
    have h0 : TD D (0 : (J ⊕ L) ⊕ M → ℝ) = 0 := by
      have := TD_sub D (0 : (J ⊕ L) ⊕ M → ℝ) 0
      rwa [sub_self, sub_self] at this
    have h1 := TD_sub D x (0 - y)
    rw [TD_sub D 0 y, h0, zero_sub, zero_sub, sub_neg_eq_add, sub_neg_eq_add] at h1
    exact h1
  map_smul' c x := by
    funext a
    cases a <;>
      simp only [TD, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Sum.elim_inl, Sum.elim_inr,
        mul_sub, Finset.mul_sum] <;> congr 1 <;>
      exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- The projection of a point on a null section lies on a null section. -/
theorem null_proj {d : ℝ} (hd : 0 ≤ d) {K : Set ((J ⊕ L) ⊕ M → ℝ)} {X : M → J → ℝ}
    {D : J ⊕ M → L → ℝ} {x : (J ⊕ L) ⊕ M → ℝ} (hx : x ∈ nullPts d K (glue X D)) :
    TD D x ∈ nullPts d (TD D '' K) X := by
  obtain ⟨hxK, h0⟩ := hx
  refine ⟨mem_image_of_mem _ hxK, ?_⟩
  have hT := (LinearMap.toContinuousLinearMap (tdLin (J := J) (L := L) (M := M) D)).lipschitz
  have hsub : {y | y ∈ TD D '' K ∧ PA X y = PA X (TD D x)} ⊆
      LinearMap.toContinuousLinearMap (tdLin (J := J) (L := L) (M := M) D) ''
        {z | z ∈ K ∧ PA (glue X D) z = PA (glue X D) x} := by
    rintro y ⟨⟨z, hz, rfl⟩, hy⟩
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    rw [← PA_TD, ← PA_TD, hy]
  refine measure_mono_null hsub (le_antisymm ((hT.hausdorffMeasure_image_le hd _).trans ?_) bot_le)
  rw [h0, mul_zero]

end NullSec
