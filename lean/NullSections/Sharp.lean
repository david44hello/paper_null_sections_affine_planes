-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Grass.PermTransfer

/-!
# Sharpness

The `(m + j)`-fold product of a compact null set of dimension one with itself.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

private def meshSize (n : ℕ) : ℕ := 2 ^ (n * n)

private lemma meshSize_pos (n : ℕ) : 0 < (meshSize n : ℝ) := by
  unfold meshSize
  positivity

private lemma meshSize_ge (n : ℕ) : (2 : ℝ) ^ n ≤ meshSize n := by
  simp only [meshSize, Nat.cast_pow, Nat.cast_ofNat]
  apply pow_le_pow_right₀ (by norm_num)
  cases n with
  | zero => simp
  | succ n => nlinarith

private noncomputable def gridPoint (n : ℕ) (t : ℝ) : ℝ :=
  (⌊t * meshSize n⌋₊ : ℝ) / meshSize n

private lemma gridPoint_nonneg (n : ℕ) (t : ℝ) : 0 ≤ gridPoint n t := by
  unfold gridPoint
  positivity

private lemma gridPoint_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : gridPoint n t ≤ t := by
  rw [gridPoint, div_le_iff₀ (meshSize_pos n)]
  exact Nat.floor_le (mul_nonneg ht (meshSize_pos n).le)

private lemma gridPoint_error (n : ℕ) (t : ℝ) :
    t - gridPoint n t ≤ 1 / meshSize n := by
  rw [sub_le_iff_le_add, gridPoint, ← add_div, le_div_iff₀ (meshSize_pos n)]
  linarith [Nat.lt_floor_add_one (t * (meshSize n : ℝ))]

private lemma gridPoint_mono (n : ℕ) : Monotone (gridPoint n) := by
  intro x y h
  unfold gridPoint
  apply div_le_div_of_nonneg_right _ (meshSize_pos n).le
  exact_mod_cast Nat.floor_mono (mul_le_mul_of_nonneg_right h (meshSize_pos n).le)

private lemma le_gridPoint (n : ℕ) {x y : ℝ} (hxy : x ≤ y) {a : ℕ}
    (ha : x * meshSize n = a) : x ≤ gridPoint n y := by
  rw [gridPoint, le_div_iff₀ (meshSize_pos n), ha]
  have h : (a : ℝ) ≤ y * meshSize n := by
    rw [← ha]
    exact mul_le_mul_of_nonneg_right hxy (meshSize_pos n).le
  exact_mod_cast Nat.le_floor h

private lemma gridPoint_refine {i n : ℕ} (hin : i ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    gridPoint i t ≤ gridPoint n t := by
  obtain ⟨c, hc⟩ : meshSize i ∣ meshSize n :=
    pow_dvd_pow 2 (Nat.mul_le_mul hin hin)
  apply le_gridPoint n (gridPoint_le i ht) (a := ⌊t * meshSize i⌋₊ * c)
  rw [hc, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
  unfold gridPoint
  rw [div_mul_cancel₀ _ (meshSize_pos i).ne']

private lemma gridPoint_comp {i n : ℕ} (hin : i ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    gridPoint i (gridPoint n t) = gridPoint i t := by
  apply le_antisymm (gridPoint_mono i (gridPoint_le n ht))
  apply le_gridPoint i (gridPoint_refine hin ht) (a := ⌊t * meshSize i⌋₊)
  exact div_mul_cancel₀ _ (meshSize_pos i).ne'

private noncomputable def stairSum (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, gridPoint i t / 2 ^ (i + 1)

private noncomputable def stair (n : ℕ) (t : ℝ) : ℝ :=
  stairSum n t + t / 2 ^ n

private lemma stairSum_succ (n : ℕ) (t : ℝ) :
    stairSum (n + 1) t = stairSum n t + gridPoint n t / 2 ^ (n + 1) := by
  simp [stairSum, Finset.sum_range_succ]

private lemma stairSum_mono (n : ℕ) : Monotone (stairSum n) := by
  intro x y h
  unfold stairSum
  exact Finset.sum_le_sum fun i _ ↦
    div_le_div_of_nonneg_right (gridPoint_mono i h) (by positivity)

private lemma stairSum_gridPoint (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    stairSum n (gridPoint n t) = stairSum n t := by
  unfold stairSum
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [gridPoint_comp (Finset.mem_range.mp hi).le ht]

private lemma stair_mono (n : ℕ) : Monotone (stair n) := by
  intro x y h
  exact add_le_add (stairSum_mono n h) (div_le_div_of_nonneg_right h (by positivity))

private lemma stair_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ stair n t := by
  unfold stair stairSum
  apply add_nonneg
  · exact Finset.sum_nonneg fun i _ ↦ div_nonneg (gridPoint_nonneg i t) (by positivity)
  · positivity

private lemma stair_antitone {t : ℝ} (ht : 0 ≤ t) :
    Antitone (fun n ↦ stair n t) := by
  apply antitone_nat_of_succ_le
  intro n
  change stair (n + 1) t ≤ stair n t
  rw [stair, stair, stairSum_succ, pow_succ, div_mul_eq_div_div, div_mul_eq_div_div]
  have h := div_le_div_of_nonneg_right (gridPoint_le n ht)
    (by positivity : 0 ≤ (2 : ℝ) ^ n)
  linarith

private lemma stair_gridPoint_le (n l : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    stair n (gridPoint n t) ≤ stair l t := by
  rcases le_total l n with h | h
  · exact (stair_mono n (gridPoint_le n ht)).trans (stair_antitone ht h)
  have haux : stair n (gridPoint n t) ≤ stairSum l t + gridPoint n t / 2 ^ l := by
    induction l, h using Nat.le_induction with
    | base =>
      rw [stair, stairSum_gridPoint n ht]
    | succ l hl ih =>
      refine ih.trans ?_
      rw [stairSum_succ, pow_succ, div_mul_eq_div_div, div_mul_eq_div_div]
      have hle := div_le_div_of_nonneg_right (gridPoint_refine hl ht)
        (by positivity : 0 ≤ (2 : ℝ) ^ l)
      linarith
  exact haux.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (gridPoint_le n ht) (by positivity)))

private noncomputable def stairLimit (t : ℝ) : ℝ :=
  ⨅ n : ℕ, stair n t

private lemma stairLimit_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    stairLimit t ≤ stair n t := by
  apply ciInf_le
  refine ⟨0, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact stair_nonneg i ht

private lemma stairLimit_lower (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    stair n (gridPoint n t) ≤ stairLimit t :=
  le_ciInf fun l ↦ stair_gridPoint_le n l ht

private lemma stairLimit_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    stairLimit x ≤ stairLimit y := by
  apply le_ciInf
  intro n
  exact (stairLimit_le n hx).trans (stair_mono n hxy)

private lemma stairLimit_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    stairLimit t ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact le_ciInf fun n ↦ stair_nonneg n ht.1
  · have h := stairLimit_le 0 ht.1
    simpa [stair, stairSum] using h.trans (by simpa [stair, stairSum] using ht.2 :
      stair 0 t ≤ 1)

private noncomputable def stairCover (n : ℕ) : Set ℝ :=
  ⋃ i : Fin (meshSize n + 1),
    Icc (stair n ((i.val : ℝ) / meshSize n))
      (stair n ((i.val : ℝ) / meshSize n) + (1 / meshSize n) / 2 ^ n)

private lemma stairCover_closed (n : ℕ) : IsClosed (stairCover n) := by
  unfold stairCover
  exact isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc

private lemma stairLimit_mem_cover (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    stairLimit t ∈ stairCover n := by
  have hi : ⌊t * meshSize n⌋₊ ≤ meshSize n := by
    have h : (⌊t * meshSize n⌋₊ : ℝ) ≤ meshSize n := by
      refine (Nat.floor_le (mul_nonneg ht.1 (meshSize_pos n).le)).trans ?_
      simpa using mul_le_mul_of_nonneg_right ht.2 (meshSize_pos n).le
    exact_mod_cast h
  let i : Fin (meshSize n + 1) := ⟨⌊t * meshSize n⌋₊, Nat.lt_succ_of_le hi⟩
  refine mem_iUnion.mpr ⟨i, ?_⟩
  change stairLimit t ∈ Icc (stair n (gridPoint n t))
    (stair n (gridPoint n t) + (1 / meshSize n) / 2 ^ n)
  refine ⟨stairLimit_lower n ht.1, (stairLimit_le n ht.1).trans ?_⟩
  rw [stair, stair, stairSum_gridPoint n ht.1]
  have h := div_le_div_of_nonneg_right (gridPoint_error n t)
    (by positivity : 0 ≤ (2 : ℝ) ^ n)
  rw [sub_div] at h
  linarith

private lemma stairCover_volume (n : ℕ) :
    volume (stairCover n) ≤ ENNReal.ofReal (2 / (2 : ℝ) ^ n) := by
  let d : ℝ := (1 / meshSize n) / 2 ^ n
  have hd : 0 ≤ d := by unfold d; positivity
  have hB : 1 ≤ (meshSize n : ℝ) :=
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)).trans (meshSize_ge n)
  calc
    volume (stairCover n) ≤
        ∑' i : Fin (meshSize n + 1),
          volume (Icc (stair n ((i.val : ℝ) / meshSize n))
            (stair n ((i.val : ℝ) / meshSize n) + d)) :=
      measure_iUnion_le _
    _ = ((meshSize n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal d := by
      rw [tsum_fintype]
      simp [Real.volume_Icc, nsmul_eq_mul]
    _ = ENNReal.ofReal (((meshSize n : ℝ) + 1) * d) := by
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (by positivity) (by norm_num)]
      simp
    _ ≤ ENNReal.ofReal (2 / (2 : ℝ) ^ n) := by
      apply ENNReal.ofReal_le_ofReal
      unfold d
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (meshSize_pos n)]
      linarith

private lemma tendsto_div_two_pow (a : ℝ) :
    Tendsto (fun n : ℕ ↦ a / (2 : ℝ) ^ n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

private noncomputable def thinSet : Set ℝ :=
  Icc 0 1 ∩ ⋂ n : ℕ, stairCover n

private lemma thinSet_compact : IsCompact thinSet :=
  isCompact_Icc.inter_right (isClosed_iInter stairCover_closed)

private lemma thinSet_subset : thinSet ⊆ Icc (0 : ℝ) 1 :=
  inter_subset_left

private lemma stairLimit_mem_thinSet {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    stairLimit t ∈ thinSet :=
  ⟨stairLimit_mem ht, mem_iInter.mpr fun n ↦ stairLimit_mem_cover n ht⟩

private lemma thinSet_null : volume thinSet = 0 := by
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 / (2 : ℝ) ^ n))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_div_two_pow 2)
  apply le_antisymm _ bot_le
  apply ge_of_tendsto' hlim
  intro n
  refine (measure_mono ?_).trans (stairCover_volume n)
  exact fun t ht ↦ mem_iInter.mp ht.2 n

private lemma stairLimit_gap_ordered (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    dist x y ≤ 1 / meshSize n + (2 : ℝ) ^ n * dist (stairLimit x) (stairLimit y) := by
  have hy := hx.trans hxy
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy),
    abs_of_nonpos (sub_nonpos.mpr (stairLimit_mono hx hxy))]
  have h0 := gridPoint_error n y
  rcases le_total x (gridPoint n y) with h | h
  · have h₁ := stairLimit_le n hx
    have h₂ := stairLimit_lower n hy
    have h₃ := stairSum_mono n h
    unfold stair at h₁ h₂
    have h₄ : (gridPoint n y - x) / (2 : ℝ) ^ n ≤
        stairLimit y - stairLimit x := by
      rw [sub_div]
      linarith
    have h₅ := (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)).mp h₄
    nlinarith
  · have h₁ := mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ n)
      (sub_nonneg.mpr (stairLimit_mono hx hxy))
    nlinarith

private lemma stairLimit_gap (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    dist x y ≤ 1 / meshSize n + (2 : ℝ) ^ n * dist (stairLimit x) (stairLimit y) := by
  rcases le_total x y with h | h
  · exact stairLimit_gap_ordered n hx h
  · rw [dist_comm x y, dist_comm (stairLimit x) (stairLimit y)]
    exact stairLimit_gap_ordered n hy h

private lemma stairLimit_inj {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : stairLimit x = stairLimit y) : x = y := by
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  apply ge_of_tendsto' (tendsto_div_two_pow 1)
  intro n
  have hgap := stairLimit_gap n hx hy
  rw [h, dist_self, mul_zero, add_zero] at hgap
  exact hgap.trans (one_div_le_one_div_of_le (by positivity) (meshSize_ge n))

private lemma near_two_pow {w : ℝ} (hw : 0 < w) (hw₁ : w ≤ 1) :
    ∃ a : ℕ, (2 : ℝ) ^ a ≤ w⁻¹ ∧ w⁻¹ < (2 : ℝ) ^ (a + 1) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt w⁻¹ (by norm_num : (1 : ℝ) < 2)
  induction n with
  | zero =>
    rw [pow_zero] at hn
    exact False.elim ((not_lt_of_ge ((one_le_inv₀ hw).mpr hw₁)) hn)
  | succ n ih =>
    rcases le_or_gt ((2 : ℝ) ^ n) w⁻¹ with h | h
    · exact ⟨n, h, hn⟩
    · exact ih h

private lemma meshSize_bound {w : ℝ} (hw : 0 < w) (a N : ℕ)
    (ha : w⁻¹ < (2 : ℝ) ^ (a + 1)) :
    1 / (meshSize (a + (N + 1)) : ℝ) ≤ w ^ N := by
  have h : (w⁻¹) ^ N ≤ (meshSize (a + (N + 1)) : ℝ) := by
    simp only [meshSize, Nat.cast_pow, Nat.cast_ofNat]
    refine (pow_le_pow_left₀ (by positivity) ha.le N).trans ?_
    rw [← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    exact Nat.mul_le_mul (by omega) (by omega)
  simpa [one_div] using one_div_le_one_div_of_le
    (by positivity : 0 < (w⁻¹) ^ N) h

private lemma stairLimit_small_scale (s : ℝ) (hs : s < 1) (N : ℕ)
    (hN : s ≤ (N : ℝ) * (1 - s)) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    ∃ n : ℕ, 1 / (meshSize n : ℝ) + (2 : ℝ) ^ n * r ≤
      (1 + (2 : ℝ) ^ (N + 1)) * r ^ s := by
  let w := r ^ (1 - s)
  have hw : 0 < w := Real.rpow_pos_of_pos hr _
  have hw₁ : w ≤ 1 := Real.rpow_le_one hr.le hr₁ (by linarith)
  obtain ⟨a, ha, ha'⟩ := near_two_pow hw hw₁
  have hmesh := meshSize_bound hw a N ha'
  have hwN : w ^ N ≤ r ^ s := by
    dsimp [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    apply Real.rpow_le_rpow_of_exponent_ge hr hr₁
    linarith
  have he : w * r ^ s = r := by
    dsimp [w]
    rw [← Real.rpow_add hr, sub_add_cancel, Real.rpow_one]
  have haw : (2 : ℝ) ^ a * w ≤ 1 := by
    rw [← one_div] at ha
    exact (le_div_iff₀ hw).mp ha
  have hscale : (2 : ℝ) ^ (a + (N + 1)) * r ≤ (2 : ℝ) ^ (N + 1) * r ^ s := by
    calc
      _ = (2 : ℝ) ^ (N + 1) * (((2 : ℝ) ^ a * w) * r ^ s) := by
        rw [pow_add, mul_assoc ((2 : ℝ) ^ a) w, he]
        ring
      _ ≤ (2 : ℝ) ^ (N + 1) * (1 * r ^ s) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right haw (Real.rpow_nonneg hr.le s)) (by positivity)
      _ = _ := by rw [one_mul]
  refine ⟨a + (N + 1), ?_⟩
  rw [add_mul, one_mul]
  exact add_le_add (hmesh.trans hwN) hscale

private lemma stairLimit_modulus (s : ℝ) (hs₀ : 0 ≤ s) (hs : s < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ∀ r : ℝ, 0 ≤ r → dist (stairLimit x) (stairLimit y) ≤ r →
        dist x y ≤ C * r ^ s := by
  obtain ⟨N, hN⟩ := exists_nat_gt (s / (1 - s))
  have hN' := (div_lt_iff₀ (sub_pos.mpr hs)).mp hN
  let C : ℝ := 1 + 2 ^ (N + 1)
  have hC : 1 ≤ C := by
    unfold C
    linarith [show (0 : ℝ) < 2 ^ (N + 1) by positivity]
  refine ⟨C, hC, ?_⟩
  intro x hx y hy r hr hd
  rcases hr.eq_or_lt with hr | hr
  · subst r
    have he := dist_eq_zero.mp (le_antisymm hd dist_nonneg)
    rw [stairLimit_inj hx.1 hy.1 he, dist_self]
    exact mul_nonneg (zero_le_one.trans hC) (Real.rpow_nonneg le_rfl _)
  rcases le_total r 1 with hr₁ | hr₁
  · obtain ⟨n, hn⟩ := stairLimit_small_scale s hs N hN'.le hr hr₁
    exact (stairLimit_gap n hx.1 hy.1).trans
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by positivity))).trans hn)
  · have hdist : dist x y ≤ 1 := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    exact hdist.trans (one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hr₁ hs₀))

private noncomputable def stairMap (t : ℝ) : ℝ :=
  stairLimit (max t 0)

private lemma stairMap_measurable : Measurable stairMap := by
  have h : Monotone stairMap := by
    intro x y hxy
    exact stairLimit_mono (le_max_right x 0) (max_le_max hxy le_rfl)
  exact h.measurable

private lemma stairMap_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    stairMap t = stairLimit t := by
  simp [stairMap, max_eq_left ht.1]

private noncomputable def sourceMeasure : Measure ℝ :=
  volume.restrict (Icc 0 1)

private lemma sourceMeasure_prob : IsProbabilityMeasure sourceMeasure := by
  constructor
  simp [sourceMeasure, Real.volume_Icc]

private lemma stairMap_supported :
    sourceMeasure.map stairMap thinSetᶜ = 0 := by
  rw [Measure.map_apply stairMap_measurable thinSet_compact.measurableSet.compl,
    sourceMeasure, Measure.restrict_apply
      (stairMap_measurable thinSet_compact.measurableSet.compl)]
  have he : stairMap ⁻¹' thinSetᶜ ∩ Icc (0 : ℝ) 1 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    have hm : stairMap t ∈ thinSet := by
      rw [stairMap_eq ht.2]
      exact stairLimit_mem_thinSet ht.2
    exact ht.1 hm
  rw [he, measure_empty]

private lemma stairMap_ball (s C : ℝ) (hC : 1 ≤ C)
    (hmod : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ∀ r : ℝ, 0 ≤ r → dist (stairLimit x) (stairLimit y) ≤ r →
        dist x y ≤ C * r ^ s) (x r : ℝ) (hr : 0 < r) :
    sourceMeasure.map stairMap (closedBall x r) ≤
      ENNReal.ofReal ((2 * C * 2 ^ s) * r ^ s) := by
  rw [Measure.map_apply stairMap_measurable isClosed_closedBall.measurableSet,
    sourceMeasure, Measure.restrict_apply
      (stairMap_measurable isClosed_closedBall.measurableSet)]
  let S := stairMap ⁻¹' closedBall x r ∩ Icc (0 : ℝ) 1
  change volume S ≤ _
  rcases S.eq_empty_or_nonempty with hS | ⟨t, ht⟩
  · rw [hS, measure_empty]
    exact bot_le
  let d := C * (2 * r) ^ s
  have hsub : S ⊆ Icc (t - d) (t + d) := by
    intro u hu
    have h₁ : dist (stairMap u) x ≤ r := mem_closedBall.mp hu.1
    have h₂ : dist (stairMap t) x ≤ r := mem_closedBall.mp ht.1
    have h₃ : dist (stairLimit u) (stairLimit t) ≤ 2 * r := by
      rw [← stairMap_eq hu.2, ← stairMap_eq ht.2]
      have h₄ := dist_triangle_right (stairMap u) (stairMap t) x
      linarith
    have h₅ : dist u t ≤ d := hmod u hu.2 t ht.2 (2 * r) (by positivity) h₃
    rw [Real.dist_eq, abs_le] at h₅
    exact ⟨by linarith [h₅.1], by linarith [h₅.2]⟩
  refine (measure_mono hsub).trans ?_
  rw [Real.volume_Icc]
  apply ENNReal.ofReal_le_ofReal
  unfold d
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
  apply le_of_eq
  ring

theorem exists_null_dim_one :
    ∃ C₀ : Set ℝ, IsCompact C₀ ∧ C₀ ⊆ Icc 0 1 ∧ volume C₀ = 0 ∧
      ∀ s : ℝ, 0 ≤ s → s < 1 → ∃ (ν : Measure ℝ) (C : ℝ), IsProbabilityMeasure ν ∧ ν C₀ᶜ = 0 ∧
        ∀ x r, 0 < r → ν (closedBall x r) ≤ ENNReal.ofReal (C * r ^ s) := by
  refine ⟨thinSet, thinSet_compact, thinSet_subset, thinSet_null, ?_⟩
  intro s hs₀ hs
  obtain ⟨C, hC, hmod⟩ := stairLimit_modulus s hs₀ hs
  haveI : IsProbabilityMeasure sourceMeasure := sourceMeasure_prob
  refine ⟨sourceMeasure.map stairMap, 2 * C * 2 ^ s,
    (Measure.isProbabilityMeasure_map_iff stairMap_measurable.aemeasurable).2 inferInstance,
    stairMap_supported, ?_⟩
  exact stairMap_ball s C hC hmod

private def coordBox (ι : Type*) (D : Set ℝ) : Set (ι → ℝ) :=
  {x | ∀ i, x i ∈ D}

private lemma coordBox_pi (D : Set ℝ) :
    coordBox ι D = (univ : Set ι).pi fun _ ↦ D := by
  ext x
  simp [coordBox, Set.mem_pi]

private lemma coordBox_compact {D : Set ℝ} (hD : IsCompact D) :
    IsCompact (coordBox ι D) := by
  rw [coordBox_pi]
  exact isCompact_univ_pi fun _ ↦ hD

private lemma coordBox_mono {D F : Set ℝ} (h : D ⊆ F) :
    coordBox ι D ⊆ coordBox ι F :=
  fun _ hx i ↦ h (hx i)

open Real in
private lemma coordBox_null (j : ℕ) (hj : 1 ≤ j) :
    μH[j] (coordBox (Fin j) thinSet) = 0 := by
  have hv : volume (coordBox (Fin j) thinSet) = 0 := by
    rw [coordBox_pi]
    change Measure.pi (fun _ : Fin j ↦ (volume : Measure ℝ))
      ((univ : Set (Fin j)).pi fun _ ↦ thinSet) = 0
    rw [Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hj⟩ : Fin j)) thinSet_null
  have he : μH[j] = (volume : Measure (Fin j → ℝ)) := by
    simpa using (hausdorffMeasure_pi_real (ι := Fin j))
  rw [he]
  exact hv

private noncomputable def stairInverse (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ x ∈ Icc (0 : ℝ) 1, stairLimit x = t then Classical.choose h else 0

private lemma stairInverse_spec {t : ℝ} (ht : t ∈ stairLimit '' Icc (0 : ℝ) 1) :
    stairInverse t ∈ Icc (0 : ℝ) 1 ∧ stairLimit (stairInverse t) = t := by
  classical
  have h : ∃ x ∈ Icc (0 : ℝ) 1, stairLimit x = t := ht
  rw [stairInverse, dif_pos h]
  exact Classical.choose_spec h

private lemma stairInverse_left {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    stairInverse (stairLimit x) = x := by
  have h := stairInverse_spec (mem_image_of_mem stairLimit hx)
  exact stairLimit_inj h.1.1 hx.1 h.2

private noncomputable def inverseCoords (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ stairInverse (x i)

private noncomputable def encodedBox (ι : Type*) : Set (ι → ℝ) :=
  coordBox ι (stairLimit '' Icc (0 : ℝ) 1)

private lemma encodedBox_subset :
    encodedBox ι ⊆ coordBox ι thinSet := by
  apply coordBox_mono
  rintro _ ⟨x, hx, rfl⟩
  exact stairLimit_mem_thinSet hx

private lemma inverseCoords_surj :
    coordBox ι (Icc (0 : ℝ) 1) ⊆ inverseCoords '' encodedBox ι := by
  intro x hx
  refine ⟨fun i ↦ stairLimit (x i), ?_, ?_⟩
  · exact fun i ↦ mem_image_of_mem stairLimit (hx i)
  · funext i
    exact stairInverse_left (hx i)

private lemma inverseCoords_holder (s : ℝ≥0) (hs : (s : ℝ) < 1) :
    ∃ C : ℝ≥0, HolderOnWith C s inverseCoords (encodedBox ι) := by
  obtain ⟨C, hC, hmod⟩ := stairLimit_modulus s s.coe_nonneg hs
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  refine ⟨Real.toNNReal C, ?_⟩
  intro x hx y hy
  have hdist : dist (inverseCoords x) (inverseCoords y) ≤ C * dist x y ^ (s : ℝ) := by
    apply (dist_pi_le_iff (mul_nonneg hC₀ (Real.rpow_nonneg dist_nonneg _))).2
    intro i
    have h₁ := stairInverse_spec (hx i)
    have h₂ := stairInverse_spec (hy i)
    apply hmod _ h₁.1 _ h₂.1 _ dist_nonneg
    rw [h₁.2, h₂.2]
    exact dist_le_pi_dist x y i
  have h := ENNReal.ofReal_le_ofReal hdist
  rw [ENNReal.ofReal_mul hC₀,
    ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg s.coe_nonneg] at h
  rw [edist_dist, edist_dist]
  exact h

private lemma coordBox_interior :
    (interior (coordBox ι (Icc (0 : ℝ) 1))).Nonempty := by
  let U : Set (ι → ℝ) := ⋂ i : ι, (fun x : ι → ℝ ↦ x i) ⁻¹' Ioo (0 : ℝ) 1
  have hU : IsOpen U :=
    isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_apply i)
  have hsub : U ⊆ coordBox ι (Icc (0 : ℝ) 1) := by
    intro x hx i
    have hi : x i ∈ Ioo (0 : ℝ) 1 := mem_iInter.mp hx i
    exact ⟨hi.1.le, hi.2.le⟩
  refine ⟨fun _ ↦ 1 / 2, (interior_maximal hsub hU) ?_⟩
  apply mem_iInter.mpr
  intro i
  change (1 / 2 : ℝ) ∈ Ioo 0 1
  norm_num

private lemma coordBox_dim_lower (ι : Type*) [Fintype ι] :
    (Fintype.card ι : ℝ≥0∞) ≤ dimH (coordBox ι thinSet) := by
  have hcube : dimH (coordBox ι (Icc (0 : ℝ) 1)) = (Fintype.card ι : ℝ≥0∞) := by
    rw [Real.dimH_of_nonempty_interior coordBox_interior]
    simp
  have hbound : ∀ s : ℝ, 0 < s → s < 1 →
      ENNReal.ofReal ((Fintype.card ι : ℝ) * s) ≤ dimH (coordBox ι thinSet) := by
    intro s hs hs₁
    let t : ℝ≥0 := ⟨s, hs.le⟩
    have ht : 0 < t := hs
    obtain ⟨C, hC⟩ := inverseCoords_holder (ι := ι) t hs₁
    have hdim : (Fintype.card ι : ℝ≥0∞) ≤ dimH (encodedBox ι) / (t : ℝ≥0∞) := by
      rw [← hcube]
      exact (dimH_mono inverseCoords_surj).trans (hC.dimH_image_le ht)
    have ht₀ : (t : ℝ≥0∞) ≠ 0 := by exact_mod_cast ht.ne'
    have ht' : (t : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    have hmul : (Fintype.card ι : ℝ≥0∞) * t ≤ dimH (encodedBox ι) := by
      calc
        _ ≤ dimH (encodedBox ι) / (t : ℝ≥0∞) * t := by gcongr
        _ = _ := ENNReal.div_mul_cancel ht₀ ht'
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    have he : ENNReal.ofReal s = (t : ℝ≥0∞) := by
      change ENNReal.ofReal (t : ℝ) = (t : ℝ≥0∞)
      exact ENNReal.ofReal_coe_nnreal
    rw [he]
    exact hmul.trans (dimH_mono encodedBox_subset)
  have hlim : Tendsto (fun s : ℝ ↦ ENNReal.ofReal ((Fintype.card ι : ℝ) * s))
      (𝓝[<] 1) (𝓝 (Fintype.card ι : ℝ≥0∞)) := by
    have hc : Continuous (fun s : ℝ ↦ ENNReal.ofReal ((Fintype.card ι : ℝ) * s)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
    simpa [ContinuousWithinAt] using
      (hc.continuousWithinAt (s := Iio (1 : ℝ)) (x := 1))
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with s hs₁ hs
  exact hbound s hs hs₁

private lemma coordBox_dim (ι : Type*) [Fintype ι] :
    dimH (coordBox ι thinSet) = (Fintype.card ι : ℝ≥0∞) := by
  apply le_antisymm _ (coordBox_dim_lower ι)
  refine (dimH_mono (subset_univ (coordBox ι thinSet))).trans ?_
  have hi : (interior (univ : Set (ι → ℝ))).Nonempty := by
    simp
  rw [Real.dimH_of_nonempty_interior hi]
  simp

private abbrev Parameters (j m : ℕ) := (Fin j ⊕ Fin m) → ℝ

private def firstBlock {j m : ℕ} (a : Parameters j m) : Fin j → ℝ :=
  fun i ↦ a (Sum.inl i)

private noncomputable def padBlock (j k : ℕ) : (Fin j → ℝ) →ₗ[ℝ] E k where
  toFun u := WithLp.toLp 2 fun i : Fin k ↦ if h : i.val < j then u ⟨i.val, h⟩ else 0
  map_add' u v := by
    ext i
    by_cases h : i.val < j <;> simp [h]
  map_smul' c u := by
    ext i
    by_cases h : i.val < j <;> simp [h]

private noncomputable def paramBlocks (j k m : ℕ) :
    Parameters j m →ₗ[ℝ] Grass.Z k m where
  toFun a := (padBlock j k (firstBlock a), WithLp.toLp 2 fun i ↦ a (Sum.inr i))
  map_add' a b := by
    apply Prod.ext
    · exact map_add (padBlock j k) (firstBlock a) (firstBlock b)
    · rfl
  map_smul' c a := by
    apply Prod.ext
    · exact map_smul (padBlock j k) c (firstBlock a)
    · rfl

private noncomputable def paramEmbed (j k m : ℕ) :
    Parameters j m →ₗ[ℝ] E (k + m) :=
  (Grass.glue k m).toLinearEquiv.toLinearMap.comp (paramBlocks j k m)

private lemma paramEmbed_apply {j k m : ℕ} (a : Parameters j m) :
    paramEmbed j k m a = Grass.glue k m (paramBlocks j k m a) :=
  rfl

private noncomputable def paramProject (j k m : ℕ) (hjk : j ≤ k) :
    E (k + m) →ₗ[ℝ] Parameters j m where
  toFun x := Sum.elim
    (fun i ↦ ((Grass.glue k m).symm x).1 (Fin.castLE hjk i))
    (fun i ↦ ((Grass.glue k m).symm x).2 i)
  map_add' x y := by
    funext i
    cases i <;> simp
  map_smul' c x := by
    funext i
    cases i <;> simp

private lemma paramProject_embed {j k m : ℕ} (hjk : j ≤ k) (a : Parameters j m) :
    paramProject j k m hjk (paramEmbed j k m a) = a := by
  rw [paramEmbed_apply]
  funext i
  cases i with
  | inl i =>
    change ((Grass.glue k m).symm (Grass.glue k m (paramBlocks j k m a))).1
      (Fin.castLE hjk i) = a (Sum.inl i)
    rw [ContinuousLinearEquiv.symm_apply_apply]
    change (if h : i.val < j then firstBlock a ⟨i.val, h⟩ else 0) = a (Sum.inl i)
    rw [dif_pos i.isLt]
    rfl
  | inr i =>
    change ((Grass.glue k m).symm (Grass.glue k m (paramBlocks j k m a))).2 i =
      a (Sum.inr i)
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl

private lemma paramEmbed_dim {j k m : ℕ} (hjk : j ≤ k) :
    dimH (paramEmbed j k m '' coordBox (Fin j ⊕ Fin m) thinSet) = (m + j : ℕ) := by
  let D := coordBox (Fin j ⊕ Fin m) thinSet
  let F := paramEmbed j k m
  let P := paramProject j k m hjk
  have hD : dimH D = (m + j : ℕ) := by
    unfold D
    rw [coordBox_dim]
    simp [Fintype.card_sum, Nat.add_comm, add_comm]
  have hsub : D ⊆ P '' (F '' D) := by
    intro a ha
    exact ⟨F a, mem_image_of_mem F ha, paramProject_embed hjk a⟩
  change dimH (F '' D) = _
  rw [← hD]
  apply le_antisymm
  · exact F.toContinuousLinearMap.lipschitz.dimH_image_le D
  · exact (dimH_mono hsub).trans (P.toContinuousLinearMap.lipschitz.dimH_image_le _)

private noncomputable def sectionLinear {k m : ℕ} (j : ℕ) (A : Grass.Mat k m) :
    (Fin j → ℝ) →ₗ[ℝ] E (k + m) :=
  (Grass.glue k m).toLinearEquiv.toLinearMap.comp
    ((padBlock j k).prod ((Matrix.toEuclideanLin A).comp (padBlock j k)))

private lemma sectionLinear_eq {j k m : ℕ} (A : Grass.Mat k m)
    (V : Submodule ℝ (E (k + m)))
    (hA : ∀ z : Grass.Z k m, Grass.glue k m z ∈ V ↔
      z.2 = Matrix.toEuclideanLin A z.1)
    (a b : Parameters j m) (hab : paramEmbed j k m b - paramEmbed j k m a ∈ V) :
    sectionLinear j A (firstBlock b - firstBlock a) =
      paramEmbed j k m b - paramEmbed j k m a := by
  let z := paramBlocks j k m b - paramBlocks j k m a
  have he : paramEmbed j k m b - paramEmbed j k m a = Grass.glue k m z := by
    rw [paramEmbed_apply, paramEmbed_apply]
    exact (map_sub (Grass.glue k m) _ _).symm
  rw [he] at hab ⊢
  have hz := (hA z).mp hab
  have hz₁ : z.1 = padBlock j k (firstBlock b - firstBlock a) :=
    (map_sub (padBlock j k) (firstBlock b) (firstBlock a)).symm
  change Grass.glue k m (padBlock j k (firstBlock b - firstBlock a),
    Matrix.toEuclideanLin A (padBlock j k (firstBlock b - firstBlock a))) =
      Grass.glue k m z
  rw [← hz₁, ← hz]

private lemma section_subset_image {j k m : ℕ} (A : Grass.Mat k m)
    (V : Submodule ℝ (E (k + m)))
    (hA : ∀ z : Grass.Z k m, Grass.glue k m z ∈ V ↔
      z.2 = Matrix.toEuclideanLin A z.1)
    (a : Parameters j m) :
    planeSection (paramEmbed j k m '' coordBox (Fin j ⊕ Fin m) thinSet)
      V (paramEmbed j k m a) ⊆
      (fun u ↦ paramEmbed j k m a + sectionLinear j A (u - firstBlock a)) ''
        coordBox (Fin j) thinSet := by
  rintro y ⟨⟨b, hb, rfl⟩, v, hv, he⟩
  have hab : paramEmbed j k m b - paramEmbed j k m a ∈ V := by
    rw [← he, add_sub_cancel_left]
    exact hv
  refine ⟨firstBlock b, fun i ↦ hb (Sum.inl i), ?_⟩
  change paramEmbed j k m a + sectionLinear j A (firstBlock b - firstBlock a) =
    paramEmbed j k m b
  rw [sectionLinear_eq A V hA a b hab, add_comm (paramEmbed j k m a), sub_add_cancel]

private lemma null_lipschitz_image {j n : ℕ} (hj : 1 ≤ j)
    (F : (Fin j → ℝ) → E n) {C : ℝ≥0} (hF : LipschitzWith C F) :
    μH[j] (F '' coordBox (Fin j) thinSet) = 0 := by
  apply le_antisymm _ bot_le
  apply le_trans
  · apply hF.hausdorffMeasure_image_le <;> positivity
  · simp [coordBox_null j hj]

private lemma section_null {j k m : ℕ} (hj : 1 ≤ j) (A : Grass.Mat k m)
    (V : Submodule ℝ (E (k + m)))
    (hA : ∀ z : Grass.Z k m, Grass.glue k m z ∈ V ↔
      z.2 = Matrix.toEuclideanLin A z.1)
    (a : Parameters j m) :
    μH[j] (planeSection (paramEmbed j k m '' coordBox (Fin j ⊕ Fin m) thinSet)
      V (paramEmbed j k m a)) = 0 := by
  let L := (sectionLinear j A).toContinuousLinearMap
  let F := fun u : Fin j → ℝ ↦ paramEmbed j k m a + L (u - firstBlock a)
  have hF : LipschitzWith ‖L‖₊ F := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    simpa only [F, dist_add_left, sub_eq_add_neg, dist_add_right] using
      L.lipschitz.dist_le_mul (u - firstBlock a) (v - firstBlock a)
  exact measure_mono_null (section_subset_image A V hA a) (null_lipschitz_image hj F hF)

theorem sharp (m k j : ℕ) (hj : 1 ≤ j) (hjk : j < k) :
    ∃ K : Set (E (k + m)), IsCompact K ∧ dimH K = (m + j : ℕ) ∧
      ∀ᵐ V ∂grassmannian (k + m) k (Nat.le_add_right k m),
        ∀ x ∈ K, μH[j] (planeSection K V.1 x) = 0 := by
  refine ⟨paramEmbed j k m '' coordBox (Fin j ⊕ Fin m) thinSet, ?_,
    paramEmbed_dim hjk.le, ?_⟩
  · exact (coordBox_compact thinSet_compact).image
      (paramEmbed j k m).toContinuousLinearMap.continuous
  · filter_upwards [Grass.ae_graph k m (N₀ := ∅) measure_empty] with V hV
    obtain ⟨A, _, hA⟩ := hV
    rintro _ ⟨a, _, rfl⟩
    exact section_null hj A V.1 hA a

end NullSec
