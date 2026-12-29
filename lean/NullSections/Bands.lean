-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Smooth
public import NullSections.Energy

/-!
# Frequency bands

Energies in one band are bounded by the masses of cubes.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

/-- The dyadic band of frequencies of size about `2ˡ`. -/
def band (l : ℕ) : Set (ι → ℝ) := {ζ | ‖ζ‖ ≤ 2 ^ l ∧ (l = 0 ∨ 2 ^ l < 2 * ‖ζ‖)}

theorem measurableSet_band (l : ℕ) : MeasurableSet (band l : Set (ι → ℝ)) :=
  (measurableSet_le measurable_norm measurable_const).inter
    ((MeasurableSet.const _).union (measurableSet_lt measurable_const
      (measurable_const.mul measurable_norm)))

theorem iUnion_band : ⋃ l, (band l : Set (ι → ℝ)) = univ := by
  refine eq_univ_of_forall fun ζ ↦ mem_iUnion.2 ?_
  have hex : ∃ l : ℕ, ‖ζ‖ ≤ 2 ^ l := by
    obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt ‖ζ‖ (one_lt_two : (1 : ℝ) < 2)
    exact ⟨l, hl.le⟩
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    have h2 := not_le.1 (Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega))
    calc (2 : ℝ) ^ Nat.find hex = 2 * 2 ^ (Nat.find hex - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel h]
      _ < 2 * ‖ζ‖ := by linarith

private theorem measurable_cell (N : ℕ) : Measurable (cell N : (ι → ℝ) → ι → ℤ) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  exact Int.measurable_floor.comp ((measurable_pi_apply i).const_mul _)

/-- A ball meets a bounded number of cubes of comparable size. -/
private theorem ball_cubes (ν : Measure (ι → ℝ)) (l : ℕ) (P : ℝ≥0∞) (hP : ∀ y, ν (cube l y) ≤ P)
    (x : ι → ℝ) (i : ℕ) : ν {y | (2 : ℝ) ^ l * ‖x - y‖ ≤ 2 ^ i} ≤
      ENNReal.ofReal ((5 : ℝ) ^ Fintype.card ι) * ENNReal.ofReal ((2 : ℝ) ^ (i * dm ι)) * P := by
  classical
  let F : Finset (ι → ℤ) :=
    Fintype.piFinset fun j ↦ Finset.Icc (cell l x j - (2 ^ i + 1)) (cell l x j + (2 ^ i + 1))
  have hsub : {y | (2 : ℝ) ^ l * ‖x - y‖ ≤ 2 ^ i} ⊆ ⋃ q ∈ F, cell l ⁻¹' {q} := by
    intro y hy
    refine mem_iUnion₂.2 ⟨cell l y, Fintype.mem_piFinset.2 fun j ↦ ?_, rfl⟩
    have h1 : |(2 : ℝ) ^ l * x j - 2 ^ l * y j| ≤ 2 ^ i := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ l)]
      refine le_trans ?_ hy
      gcongr
      exact norm_le_pi_norm (x - y) j
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    have h4 := Int.floor_le ((2 : ℝ) ^ l * x j)
    have h5 := Int.lt_floor_add_one ((2 : ℝ) ^ l * x j)
    have h6 := Int.floor_le ((2 : ℝ) ^ l * y j)
    have h7 := Int.lt_floor_add_one ((2 : ℝ) ^ l * y j)
    have h8 : ((cell l x j - (2 ^ i + 1) : ℤ) : ℝ) ≤ (cell l y j : ℤ) := by
      simp only [cell]; push_cast; linarith
    have h9 : ((cell l y j : ℤ) : ℝ) ≤ (cell l x j + (2 ^ i + 1) : ℤ) := by
      simp only [cell]; push_cast; linarith
    exact Finset.mem_Icc.2 ⟨Int.cast_le.1 h8, Int.cast_le.1 h9⟩
  have hq : ∀ q ∈ F, ν (cell l ⁻¹' {q}) ≤ P := by
    intro q _
    rcases (cell l ⁻¹' {q} : Set (ι → ℝ)).eq_empty_or_nonempty with h | ⟨y, hy⟩
    · rw [h, measure_empty]; exact bot_le
    · have h1 : (cell l ⁻¹' {q} : Set (ι → ℝ)) = cube l y := by
        ext w
        change cell l w = q ↔ cell l w = cell l y
        rw [show cell l y = q from hy]
      rw [h1]; exact hP y
  have hcard : (F.card : ℝ) ≤ (5 : ℝ) ^ Fintype.card ι * (2 : ℝ) ^ (i * dm ι) := by
    have h1 : ∀ j, (Finset.Icc (cell l x j - (2 ^ i + 1)) (cell l x j + (2 ^ i + 1))).card =
        2 * 2 ^ i + 3 := fun j ↦ by
      rw [Int.card_Icc]
      have : cell l x j + (2 ^ i + 1) + 1 - (cell l x j - (2 ^ i + 1)) =
          ((2 * 2 ^ i + 3 : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    have h2 : (2 : ℝ) ^ (i * dm ι) = ((2 : ℝ) ^ i) ^ Fintype.card ι := by
      rw [Real.rpow_mul two_pos.le, Real.rpow_natCast, Real.rpow_natCast]
    simp only [F, Fintype.card_piFinset, h1, Finset.prod_const, Finset.card_univ]
    rw [h2, ← mul_pow]
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h3 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
    linarith
  calc _ ≤ ν (⋃ q ∈ F, cell l ⁻¹' {q}) := measure_mono hsub
    _ ≤ ∑ q ∈ F, ν (cell l ⁻¹' {q}) := measure_biUnion_finset_le _ _
    _ ≤ F.card • P := Finset.sum_le_card_nsmul _ _ _ hq
    _ ≤ _ := by
        rw [nsmul_eq_mul, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
        gcongr

theorem cube_gauss : ∃ C : ℝ, 0 < C ∧ ∀ ν : Measure (ι → ℝ), ∀ (l : ℕ) (P : ℝ≥0∞),
    (∀ y, ν (cube l y) ≤ P) → ∀ x : ι → ℝ,
      ∫⁻ y, ENNReal.ofReal (Real.exp (-Real.pi * ((4 : ℝ) ^ l * nsq (x - y)))) ∂ν ≤
        ENNReal.ofReal C * P := by
  obtain ⟨S, hS, hsum⟩ := shw_sum (dm ι)
  refine ⟨(5 : ℝ) ^ Fintype.card ι * S, by positivity, fun ν l P hP x ↦ ?_⟩
  have hm : Measurable fun y : ι → ℝ ↦ (2 : ℝ) ^ l * ‖x - y‖ := by
    have : Continuous fun y : ι → ℝ ↦ (2 : ℝ) ^ l * ‖x - y‖ := by fun_prop
    exact this.measurable
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (-Real.pi * ((2 : ℝ) ^ l * ‖x - y‖) ^ 2)) ∂ν := by
        refine lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have h1 : ((2 : ℝ) ^ l * ‖x - y‖) ^ 2 ≤ (4 : ℝ) ^ l * nsq (x - y) := by
          rw [mul_pow, ← pow_mul, mul_comm l 2, pow_mul]
          norm_num
          exact norm_sq_le_nsq (x - y)
        nlinarith [Real.pi_pos]
    _ ≤ ∑' i : ℕ, ENNReal.ofReal (shw i) * (ENNReal.ofReal ((5 : ℝ) ^ Fintype.card ι) *
          ENNReal.ofReal ((2 : ℝ) ^ (i * dm ι)) * P) :=
        lintegral_exp_shell ν _ hm (fun y ↦ by positivity) _ (ball_cubes ν l P hP x)
    _ = ENNReal.ofReal ((5 : ℝ) ^ Fintype.card ι) * P *
          ∑' i : ℕ, ENNReal.ofReal (shw i * (2 : ℝ) ^ (i * dm ι)) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun i ↦ ?_
        rw [ENNReal.ofReal_mul (shw_pos i).le]
        ring
    _ ≤ ENNReal.ofReal ((5 : ℝ) ^ Fintype.card ι) * P * ENNReal.ofReal S := by gcongr
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ring

/-- The Gaussian energy at a dyadic scale is bounded by the masses of cubes. -/
private theorem gauss_scale : ∃ C : ℝ, 0 < C ∧ ∀ ν : Measure (ι → ℝ), IsFiniteMeasure ν →
    ∀ (l : ℕ) (P : ℝ≥0∞), (∀ y, ν (cube l y) ≤ P) →
      ∫⁻ ξ, ‖ft ν ξ‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ l * ξ j) ^ 2)) ≤
        ENNReal.ofReal (C * 2 ^ (l * dm ι)) * P * ν univ := by
  obtain ⟨C, hC, h⟩ := cube_gauss (ι := ι)
  refine ⟨C, hC, fun ν hν l P hP ↦ ?_⟩
  have h1 : ∏ _j : ι, ((2 : ℝ)⁻¹ ^ l)⁻¹ = (2 : ℝ) ^ (l * dm ι) := by
    rw [Finset.prod_const, Finset.card_univ, ← inv_pow, inv_inv, Real.rpow_mul two_pos.le,
      Real.rpow_natCast, Real.rpow_natCast]
  have h2 : ∀ x y : ι → ℝ, ∑ i, ((x i - y i) / (2 : ℝ)⁻¹ ^ l) ^ 2 = (4 : ℝ) ^ l * nsq (x - y) := by
    intro x y
    rw [nsq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inv_pow, div_inv_eq_mul, mul_pow, ← pow_mul, mul_comm l 2, pow_mul, Pi.sub_apply]
    norm_num
    ring
  rw [lintegral_ft_gauss ν (fun _ ↦ (2 : ℝ)⁻¹ ^ l) fun _ ↦ by positivity, h1]
  simp only [h2]
  calc _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (l * dm ι)) * ∫⁻ _, ENNReal.ofReal C * P ∂ν := by
        gcongr with x
        exact h ν l P hP x
    _ = _ := by rw [lintegral_const, ENNReal.ofReal_mul hC.le]; ring

theorem band_test : ∃ C : ℝ, 0 < C ∧ ∀ ν : Measure (ι → ℝ), IsFiniteMeasure ν →
    ∀ (l : ℕ) (P : ℝ≥0∞), (∀ y, ν (cube l y) ≤ P) →
      ∫⁻ ζ in band l, ‖ft ν ζ‖ₑ ^ 2 ≤ ENNReal.ofReal (C * 2 ^ (l * dm ι)) * P * ν univ := by
  obtain ⟨C, hC, h⟩ := gauss_scale (ι := ι)
  refine ⟨Real.exp (Real.pi * dm ι) * C, by positivity, fun ν hν l P hP ↦ ?_⟩
  have hpt : ∀ ζ ∈ (band l : Set (ι → ℝ)), ‖ft ν ζ‖ₑ ^ 2 ≤
      ENNReal.ofReal (Real.exp (Real.pi * dm ι)) * (‖ft ν ζ‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ l * ζ j) ^ 2))) := by
    intro ζ hζ
    have h1 : ∑ j, ((2 : ℝ)⁻¹ ^ l * ζ j) ^ 2 ≤ dm ι := by
      have h2 : ∀ j ∈ Finset.univ, ((2 : ℝ)⁻¹ ^ l * ζ j) ^ 2 ≤ 1 := fun j _ ↦ by
        have h3 : |(2 : ℝ)⁻¹ ^ l * ζ j| ≤ 1 := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ)⁻¹ ^ l)]
          calc (2 : ℝ)⁻¹ ^ l * |ζ j| ≤ (2 : ℝ)⁻¹ ^ l * 2 ^ l := by
                gcongr
                exact (norm_le_pi_norm ζ j).trans hζ.1
            _ = 1 := by rw [← mul_pow]; norm_num
        exact (sq_le_one_iff_abs_le_one _).2 h3
      simpa [dm] using Finset.sum_le_card_nsmul Finset.univ _ _ h2
    have h4 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (Real.pi * dm ι)) *
        ENNReal.ofReal (Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ l * ζ j) ^ 2)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
      nlinarith [Real.pi_pos]
    calc _ = ‖ft ν ζ‖ₑ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖ft ν ζ‖ₑ ^ 2 * (ENNReal.ofReal (Real.exp (Real.pi * dm ι)) *
        ENNReal.ofReal (Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ l * ζ j) ^ 2))) := by gcongr
      _ = _ := by ring
  have hm : Measurable fun ζ ↦ ‖ft ν ζ‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ l * ζ j) ^ 2)) :=
    ((continuous_ft ν).measurable.enorm.pow_const 2).mul (by fun_prop)
  calc _ ≤ _ := setLIntegral_mono' (measurableSet_band l) hpt
    _ ≤ _ := setLIntegral_le_lintegral _ _
    _ = _ := lintegral_const_mul _ hm
    _ ≤ ENNReal.ofReal (Real.exp (Real.pi * dm ι)) *
          (ENNReal.ofReal (C * 2 ^ (l * dm ι)) * P * ν univ) := by gcongr; exact h ν hν l P hP
    _ = _ := by
        rw [mul_assoc (Real.exp _), ENNReal.ofReal_mul (Real.exp_pos _).le]
        ring

/-- A small cube lies in a large cube. -/
theorem cube_anti (l i : ℕ) (y : ι → ℝ) : cube (i + l) y ⊆ cube l y := by
  intro w hw
  funext j
  have h := congrFun (show cell (i + l) w = cell (i + l) y from hw) j
  refine eq_of_forall_le_iff fun k ↦ ?_
  have h1 : ∀ z : ℝ, k ≤ ⌊(2 : ℝ) ^ l * z⌋ ↔ k * 2 ^ i ≤ ⌊(2 : ℝ) ^ (i + l) * z⌋ := fun z ↦ by
    rw [Int.le_floor, Int.le_floor]
    push_cast
    rw [pow_add, mul_assoc, mul_comm (k : ℝ)]
    exact (mul_le_mul_iff_right₀ (by positivity)).symm
  change k ≤ ⌊(2 : ℝ) ^ l * w j⌋ ↔ k ≤ ⌊(2 : ℝ) ^ l * y j⌋
  rw [h1, h1]
  change _ ≤ cell (i + l) w j ↔ _ ≤ cell (i + l) y j
  rw [h]

private theorem norm_le_PAt (A : M → κ → ℝ) (ζ : M → ℝ) : ‖ζ‖ ≤ ‖PAt A ζ‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a ↦ norm_le_pi_norm (PAt A ζ) (Sum.inr a)

private theorem PAt_le {b : ℝ} (hb : 0 < b) {A : M → κ → ℝ}
    (hA : A ∈ closedBall (0 : M → κ → ℝ) b) (ζ : M → ℝ) :
    ‖PAt A ζ‖ ≤ (1 + dm M * b) * ‖ζ‖ := by
  rw [mem_closedBall_zero_iff] at hA
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q ↦ ?_
  cases q with
  | inl i =>
    simp only [PAt, Sum.elim_inl, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    have h : ∀ a ∈ Finset.univ, ‖A a i * ζ a‖ ≤ b * ‖ζ‖ := fun a _ ↦ by
      rw [norm_mul]
      exact mul_le_mul (((norm_le_pi_norm (A a) i).trans (norm_le_pi_norm A a)).trans hA)
        (norm_le_pi_norm ζ a) (norm_nonneg _) hb.le
    calc _ ≤ Finset.univ.card • (b * ‖ζ‖) := Finset.sum_le_card_nsmul Finset.univ _ _ h
      _ = dm M * b * ‖ζ‖ := by rw [nsmul_eq_mul, Finset.card_univ]; simp only [dm]; ring
      _ ≤ _ := by gcongr; linarith
  | inr a =>
    simp only [PAt, Sum.elim_inr]
    calc ‖ζ a‖ ≤ 1 * ‖ζ‖ := by rw [one_mul]; exact norm_le_pi_norm ζ a
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)

/-- The weight that compares a band with the frequencies of the source. -/
private theorem band_weight {b : ℝ} (hb : 0 < b) (a Q : ℝ) (ha : 0 ≤ a) (hQ : 0 ≤ Q)
    {A : M → κ → ℝ} (hA : A ∈ closedBall (0 : M → κ → ℝ) b) (l : ℕ) {ζ : M → ℝ}
    (hζ : ζ ∈ (band l : Set (M → ℝ))) (ξ : κ ⊕ M → ℝ) :
    1 ≤ 2 ^ a * (2 + dm M * b) ^ Q * ((2 : ℝ)⁻¹ ^ l * (1 + ‖ξ‖)) ^ a *
      (1 + (2 : ℝ)⁻¹ ^ l * ‖ξ‖) ^ (-Q) * (1 + ‖ξ - PAt A ζ‖) ^ (a + Q) := by
  set D : ℝ := 1 + ‖ξ - PAt A ζ‖ with hD
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (norm_nonneg _)
  have hD0 : 0 < D := by linarith
  set t : ℝ := (2 : ℝ)⁻¹ ^ l with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have htl : t * 2 ^ l = 1 := by rw [ht, ← mul_pow]; norm_num
  have h1 : (2 : ℝ) ^ l ≤ 2 * (1 + ‖ζ‖) := by
    rcases hζ.2 with h | h
    · rw [h, pow_zero]; linarith [norm_nonneg ζ]
    · linarith
  have h2 : ‖PAt A ζ‖ ≤ ‖ξ‖ + ‖ξ - PAt A ζ‖ := by
    have := norm_sub_le ξ (ξ - PAt A ζ)
    rwa [sub_sub_cancel] at this
  have h3 : 1 + ‖ζ‖ ≤ (1 + ‖ξ‖) * D := by
    have := norm_le_PAt A ζ
    nlinarith [norm_nonneg ξ, norm_nonneg (ξ - PAt A ζ)]
  have h4 : 1 ≤ 2 * (t * (1 + ‖ξ‖)) * D := by
    calc 1 = t * 2 ^ l := htl.symm
      _ ≤ t * (2 * ((1 + ‖ξ‖) * D)) := by gcongr; linarith
      _ = _ := by ring
  have h5 : 1 + t * ‖ξ‖ ≤ (2 + dm M * b) * D := by
    have h6 : ‖ξ‖ ≤ ‖PAt A ζ‖ + ‖ξ - PAt A ζ‖ := by
      have := norm_add_le (PAt A ζ) (ξ - PAt A ζ)
      rwa [add_sub_cancel] at this
    have h7 : t * ‖PAt A ζ‖ ≤ 1 + dm M * b := by
      calc t * ‖PAt A ζ‖ ≤ t * ((1 + dm M * b) * 2 ^ l) := by
            gcongr
            exact (PAt_le hb hA ζ).trans (by gcongr; exact hζ.1)
        _ = (1 + dm M * b) * (t * 2 ^ l) := by ring
        _ = _ := by rw [htl, mul_one]
    have h8 : t * ‖ξ - PAt A ζ‖ ≤ ‖ξ - PAt A ζ‖ := mul_le_of_le_one_left (norm_nonneg _) ht1
    have h9 : 0 ≤ dm M * b := by positivity
    have h10 : t * ‖ξ‖ ≤ t * ‖PAt A ζ‖ + t * ‖ξ - PAt A ζ‖ := by
      rw [← mul_add]; gcongr
    nlinarith
  have hp : 0 < 1 + t * ‖ξ‖ := by positivity
  have h11 : 1 ≤ 2 ^ a * (t * (1 + ‖ξ‖)) ^ a * D ^ a := by
    rw [← Real.mul_rpow two_pos.le (by positivity), ← Real.mul_rpow (by positivity) hD0.le]
    exact Real.one_le_rpow h4 ha
  have h12 : 1 ≤ (2 + dm M * b) ^ Q * (1 + t * ‖ξ‖) ^ (-Q) * D ^ Q := by
    have h13 : (1 + t * ‖ξ‖) ^ Q ≤ (2 + dm M * b) ^ Q * D ^ Q := by
      rw [← Real.mul_rpow (by positivity) hD0.le]
      exact Real.rpow_le_rpow hp.le h5 hQ
    calc (1 : ℝ) = (1 + t * ‖ξ‖) ^ Q * (1 + t * ‖ξ‖) ^ (-Q) := by
          rw [← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero]
      _ ≤ (2 + dm M * b) ^ Q * D ^ Q * (1 + t * ‖ξ‖) ^ (-Q) := by gcongr
      _ = _ := by ring
  calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
    _ ≤ (2 ^ a * (t * (1 + ‖ξ‖)) ^ a * D ^ a) *
        ((2 + dm M * b) ^ Q * (1 + t * ‖ξ‖) ^ (-Q) * D ^ Q) :=
        mul_le_mul h11 h12 zero_le_one (by positivity)
    _ = _ := by rw [Real.rpow_add hD0]; ring

theorem band_source (b C θ R : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (h0 : 0 ≤ θ) (h2 : θ < dm κ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ ω : Measure (M → κ → ℝ), IsFiniteMeasure ω → ω (closedBall 0 b)ᶜ = 0 →
      Growth ω (dm M * dm κ - θ) C →
      ∀ ρ : Measure (κ ⊕ M → ℝ), IsFiniteMeasure ρ → ρ (closedBall 0 R)ᶜ = 0 →
      ∀ (l : ℕ) (P : ℝ≥0∞), (∀ y, ρ (cube l y) ≤ P) →
        ∫⁻ A, (∫⁻ ζ in band l, ‖ft ρ (PAt A ζ)‖ₑ ^ 2) ∂ω ≤
          ENNReal.ofReal (C₁ * 2 ^ (l * (dm M + θ))) * P * ρ univ := by
  set a : ℝ := dm κ - θ with ha
  have ha0 : 0 < a := by linarith
  set n : ℝ := dm (κ ⊕ M) with hn
  have hnk : n = dm κ + dm M := by simp [hn, dm]
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set Q : ℝ := n + 1 with hQ
  obtain ⟨C₂, hC₂, h2'⟩ := restrict_gen (M := M) (κ := κ) b C θ R (a + Q) hb hC h0 h2 (by positivity)
  obtain ⟨C₃, hC₃, h3⟩ := weight_le_gauss (ι := κ ⊕ M) (-Q)
  obtain ⟨C₄, hC₄, h4⟩ := gauss_scale (ι := κ ⊕ M)
  set C₅ : ℝ := 2 ^ a * (2 + dm M * b) ^ Q with hC₅
  have hC₅0 : 0 < C₅ := by positivity
  refine ⟨C₂ * C₅ * C₃ * C₄ * 2, by positivity, fun ω hfin hω hg ρ hρfin hρ l P hP ↦ ?_⟩
  set t : ℝ := (2 : ℝ)⁻¹ ^ l with ht
  have ht0 : 0 < t := by positivity
  let ψ : (κ ⊕ M → ℝ) → ℝ≥0∞ := fun ξ ↦
    ENNReal.ofReal (C₅ * (t * (1 + ‖ξ‖)) ^ a * (1 + t * ‖ξ‖) ^ (-Q))
  have hψ : Measurable ψ := by
    have : Measurable fun ξ : κ ⊕ M → ℝ ↦ C₅ * (t * (1 + ‖ξ‖)) ^ a * (1 + t * ‖ξ‖) ^ (-Q) := by
      fun_prop
    exact this.ennreal_ofReal
  let φ : (M → ℝ) → ℝ≥0∞ := (band l).indicator fun _ ↦ 1
  have hφ : Measurable φ := measurable_const.indicator (measurableSet_band l)
  have hw : ∀ A ∈ closedBall (0 : M → κ → ℝ) b, ∀ ζ ξ,
      φ ζ ≤ ψ ξ * ENNReal.ofReal ((1 + ‖ξ - PAt A ζ‖) ^ (a + Q)) := by
    intro A hA ζ ξ
    by_cases hζ : ζ ∈ (band l : Set (M → ℝ))
    · rw [show φ ζ = 1 from indicator_of_mem hζ _, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (band_weight hb a Q ha0.le (by positivity) hA l hζ ξ)
    · rw [show φ ζ = 0 from indicator_of_notMem hζ _]; exact bot_le
  have hmain := h2' ω hfin hω hg ρ hρfin hρ φ ψ hφ hψ hw
  have hleft : ∀ A : M → κ → ℝ, ∫⁻ ζ in band l, ‖ft ρ (PAt A ζ)‖ₑ ^ 2 =
      ∫⁻ ζ, φ ζ * ‖ft ρ (PAt A ζ)‖ₑ ^ 2 := by
    intro A
    rw [← lintegral_indicator (measurableSet_band l)]
    refine lintegral_congr fun ζ ↦ ?_
    by_cases hζ : ζ ∈ (band l : Set (M → ℝ))
    · rw [indicator_of_mem hζ, show φ ζ = 1 from indicator_of_mem hζ _, one_mul]
    · rw [indicator_of_notMem hζ, show φ ζ = 0 from indicator_of_notMem hζ _, zero_mul]
  simp only [hleft]
  refine hmain.trans ?_
  have hft : Measurable fun ξ ↦ ‖ft ρ ξ‖ₑ ^ 2 := (continuous_ft ρ).measurable.enorm.pow_const 2
  have hpt : ∀ ξ, ψ ξ * ENNReal.ofReal ((1 + ‖ξ‖) ^ (-a)) * ‖ft ρ ξ‖ₑ ^ 2 ≤
      ∑' i : ℕ, ENNReal.ofReal (C₅ * t ^ a * (C₃ * ((2 : ℝ) ^ (-Q)) ^ i)) * (‖ft ρ ξ‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ (i + l) * ξ j) ^ 2))) := by
    intro ξ
    have hx : 0 < 1 + ‖ξ‖ := by positivity
    have h5 : ψ ξ * ENNReal.ofReal ((1 + ‖ξ‖) ^ (-a)) =
        ENNReal.ofReal (C₅ * t ^ a) * ENNReal.ofReal ((1 + t * ‖ξ‖) ^ (-Q)) := by
      simp only [ψ]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        Real.mul_rpow ht0.le hx.le]
      congr 1
      have h6 : (1 + ‖ξ‖) ^ a * (1 + ‖ξ‖) ^ (-a) = 1 := by
        rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
      calc _ = C₅ * t ^ a * (1 + t * ‖ξ‖) ^ (-Q) * ((1 + ‖ξ‖) ^ a * (1 + ‖ξ‖) ^ (-a)) := by ring
        _ = _ := by rw [h6, mul_one]
    rw [h5]
    calc _ ≤ ENNReal.ofReal (C₅ * t ^ a) * (∑' i : ℕ, ENNReal.ofReal (C₃ * ((2 : ℝ) ^ (-Q)) ^ i) *
          ENNReal.ofReal (Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ i * t * ξ j) ^ 2))) *
            ‖ft ρ ξ‖ₑ ^ 2 := by gcongr; exact h3 t ξ ht0
      _ = _ := by
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
          refine tsum_congr fun i ↦ ?_
          rw [ENNReal.ofReal_mul (p := C₅ * t ^ a) (by positivity), ht]
          simp only [← pow_add]
          ring
  have hterm : ∀ i : ℕ, ∫⁻ ξ, ‖ft ρ ξ‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ (i + l) * ξ j) ^ 2)) ≤
        ENNReal.ofReal (C₄ * 2 ^ (((i + l : ℕ) : ℝ) * n)) * P * ρ univ := fun i ↦
    h4 ρ hρfin (i + l) P fun y ↦ (measure_mono (cube_anti l i y)).trans (hP y)
  have hm : ∀ i : ℕ, Measurable fun ξ : κ ⊕ M → ℝ ↦ ‖ft ρ ξ‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ (i + l) * ξ j) ^ 2)) :=
    fun i ↦ hft.mul (by fun_prop)
  have hcoef : ∀ i : ℕ, C₅ * t ^ a * (C₃ * ((2 : ℝ) ^ (-Q)) ^ i) *
      (C₄ * 2 ^ (((i + l : ℕ) : ℝ) * n)) =
        C₅ * C₃ * C₄ * 2 ^ (l * (dm M + θ)) * (1 / 2) ^ i := by
    intro i
    have e1 : t ^ a = (2 : ℝ) ^ (-(l * a)) := by
      rw [ht, inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_neg two_pos.le]
    have e2 : ((2 : ℝ) ^ (-Q)) ^ i = (2 : ℝ) ^ (-(Q * i)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, neg_mul]
    have e3 : ((1 : ℝ) / 2) ^ i = (2 : ℝ) ^ (-(i : ℝ)) := by
      rw [one_div, inv_pow, Real.rpow_neg two_pos.le, Real.rpow_natCast]
    rw [e1, e2, e3]
    have e4 : (2 : ℝ) ^ (-(l * a)) * 2 ^ (-(Q * i)) * 2 ^ (((i + l : ℕ) : ℝ) * n) =
        2 ^ (l * (dm M + θ)) * 2 ^ (-(i : ℝ)) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      congr 1
      rw [hQ, hnk, ha]
      push_cast
      ring
    calc _ = C₅ * C₃ * C₄ * ((2 : ℝ) ^ (-(l * a)) * 2 ^ (-(Q * i)) *
          2 ^ (((i + l : ℕ) : ℝ) * n)) := by ring
      _ = _ := by rw [e4]; ring
  calc _ ≤ ENNReal.ofReal C₂ * ∫⁻ ξ, ∑' i : ℕ,
          ENNReal.ofReal (C₅ * t ^ a * (C₃ * ((2 : ℝ) ^ (-Q)) ^ i)) * (‖ft ρ ξ‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ (i + l) * ξ j) ^ 2))) := by
        gcongr with ξ
        exact hpt ξ
    _ = ENNReal.ofReal C₂ * ∑' i : ℕ,
          ENNReal.ofReal (C₅ * t ^ a * (C₃ * ((2 : ℝ) ^ (-Q)) ^ i)) * ∫⁻ ξ, ‖ft ρ ξ‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ (i + l) * ξ j) ^ 2)) := by
        rw [lintegral_tsum fun i ↦ ((hm i).const_mul _).aemeasurable]
        congr 1
        exact tsum_congr fun i ↦ lintegral_const_mul _ (hm i)
    _ ≤ ENNReal.ofReal C₂ * ∑' i : ℕ,
          ENNReal.ofReal (C₅ * C₃ * C₄ * 2 ^ (l * (dm M + θ)) * (1 / 2) ^ i) * (P * ρ univ) := by
        refine mul_le_mul_right (ENNReal.tsum_le_tsum fun i ↦ ?_) _
        refine (mul_le_mul_right (hterm i) _).trans (le_of_eq ?_)
        rw [← hcoef i, ENNReal.ofReal_mul (p := C₅ * t ^ a * (C₃ * ((2 : ℝ) ^ (-Q)) ^ i))
          (by positivity)]
        ring
    _ = _ := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity)
          (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two, ← mul_assoc,
          ← mul_assoc, ← ENNReal.ofReal_mul hC₂.le]
        congr 3
        ring

end NullSec
