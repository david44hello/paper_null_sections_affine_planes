-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Bands
public import NullSections.Pair

/-!
# The upper bound for the pairing

Telescoping over the scales below the given one.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

/-- The weight of the band `l` at the scale `i`. -/
private noncomputable def ew (l i : ℕ) : ℝ :=
  min ((4 : ℝ) ^ l * (4 : ℝ)⁻¹ ^ i) ((8 : ℝ) ^ i * (8 : ℝ)⁻¹ ^ l)

private theorem ew_nonneg (l i : ℕ) : 0 ≤ ew l i := le_min (by positivity) (by positivity)

private theorem ew_low (i n : ℕ) : ew (i + n) i ≤ (2 : ℝ) ^ (-(3 * (n : ℝ))) := by
  refine (min_le_right _ _).trans (le_of_eq ?_)
  rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul,
    Real.rpow_neg two_pos.le, Real.rpow_mul two_pos.le, Real.rpow_natCast, inv_pow]
  norm_num

private theorem ew_high (l n : ℕ) : ew l (l + n) ≤ (2 : ℝ) ^ (-(2 * (n : ℝ))) := by
  refine (min_le_left _ _).trans (le_of_eq ?_)
  rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul,
    Real.rpow_neg two_pos.le, Real.rpow_mul two_pos.le, Real.rpow_natCast, inv_pow]
  norm_num

private theorem ew_rpow (a : ℝ) (h0 : 0 ≤ a) (l i : ℕ) :
    ew l i * (2 : ℝ) ^ (-(a * l)) ≤
      (2 : ℝ) ^ (-(a * i)) * ((2 : ℝ) ^ (-(2 - a))) ^ ((l : ℤ) - i).natAbs := by
  rcases le_total i l with h | h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : (((i + n : ℕ) : ℤ) - i).natAbs = n := by push_cast; simp
    rw [e]
    calc _ ≤ (2 : ℝ) ^ (-(3 * (n : ℝ))) * (2 : ℝ) ^ (-(a * (i + n : ℕ))) :=
          mul_le_mul_of_nonneg_right (ew_low i n) (by positivity)
      _ = (2 : ℝ) ^ (-(3 * (n : ℝ)) + -(a * (i + n : ℕ))) := (Real.rpow_add two_pos _ _).symm
      _ ≤ (2 : ℝ) ^ (-(a * i) + -(2 - a) * n) := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
          push_cast
          nlinarith
      _ = _ := by rw [Real.rpow_add two_pos, Real.rpow_mul two_pos.le, Real.rpow_natCast]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : ((l : ℤ) - (l + n : ℕ)).natAbs = n := by push_cast; simp
    rw [e]
    calc _ ≤ (2 : ℝ) ^ (-(2 * (n : ℝ))) * (2 : ℝ) ^ (-(a * l)) :=
          mul_le_mul_of_nonneg_right (ew_high l n) (by positivity)
      _ = (2 : ℝ) ^ (-(2 * (n : ℝ)) + -(a * l)) := (Real.rpow_add two_pos _ _).symm
      _ = (2 : ℝ) ^ (-(a * (l + n : ℕ)) + -(2 - a) * n) := by congr 1; push_cast; ring
      _ = _ := by rw [Real.rpow_add two_pos, Real.rpow_mul two_pos.le, Real.rpow_natCast]

private theorem geo_sum (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) : ∃ S : ℝ, 0 < S ∧ ∀ i : ℤ,
    ∑' l : ℕ, ENNReal.ofReal (r ^ ((l : ℤ) - i).natAbs) ≤ ENNReal.ofReal S := by
  have hs : Summable fun k : ℤ ↦ r ^ k.natAbs :=
    summable_int_iff_summable_nat_and_neg.2
      ⟨by simpa using summable_geometric_of_lt_one h0 h1,
        by simpa using summable_geometric_of_lt_one h0 h1⟩
  have hp : 0 ≤ ∑' k : ℤ, r ^ k.natAbs := tsum_nonneg fun k ↦ by positivity
  refine ⟨∑' k : ℤ, r ^ k.natAbs + 1, by linarith, fun i ↦ ?_⟩
  refine (ENNReal.tsum_comp_le_tsum_of_injective (f := fun l : ℕ ↦ (l : ℤ) - i)
    (fun x y h ↦ by simpa using h) (fun k ↦ ENNReal.ofReal (r ^ k.natAbs))).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hs]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private theorem two_rpow_lt_one {a : ℝ} (ha : 0 < a) : (2 : ℝ) ^ (-a) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)

/-- The sum over the bands and over the finer scales. -/
private theorem sum_all (a : ℝ) (h0 : 0 < a) (h2 : a < 2) : ∃ S : ℝ, 0 < S ∧ ∀ N : ℕ,
    ∑' i : ℕ, ∑' l : ℕ, ENNReal.ofReal (ew l (N + i) * (2 : ℝ) ^ (-(a * l))) ≤
      ENNReal.ofReal (S * (2 : ℝ) ^ (-(a * N))) := by
  obtain ⟨S₁, hS₁, h3⟩ := geo_sum ((2 : ℝ) ^ (-(2 - a))) (by positivity)
    (two_rpow_lt_one (by linarith))
  obtain ⟨S₂, hS₂, h4⟩ := geo_sum ((2 : ℝ) ^ (-a)) (by positivity) (two_rpow_lt_one h0)
  refine ⟨S₂ * S₁, by positivity, fun N ↦ ?_⟩
  have h5 : ∀ i : ℕ, ∑' l : ℕ, ENNReal.ofReal (ew l (N + i) * (2 : ℝ) ^ (-(a * l))) ≤
      ENNReal.ofReal (((2 : ℝ) ^ (-a)) ^ ((i : ℤ) - (0 : ℤ)).natAbs) *
        ENNReal.ofReal (S₁ * (2 : ℝ) ^ (-(a * N))) := by
    intro i
    calc _ ≤ ∑' l : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(a * (N + i : ℕ)))) *
          ENNReal.ofReal (((2 : ℝ) ^ (-(2 - a))) ^ ((l : ℤ) - (N + i : ℕ)).natAbs) := by
          refine ENNReal.tsum_le_tsum fun l ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (ew_rpow a h0.le l (N + i))
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(a * (N + i : ℕ)))) * ENNReal.ofReal S₁ := by
          rw [ENNReal.tsum_mul_left]
          exact mul_le_mul_right (h3 _) _
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have e : ((i : ℤ) - (0 : ℤ)).natAbs = i := by simp
          rw [e, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
          have e2 : (2 : ℝ) ^ (-(a * (N + i : ℕ))) = 2 ^ (-a * i) * 2 ^ (-(a * N)) := by
            rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
          rw [e2]; ring
  refine (ENNReal.tsum_le_tsum h5).trans ?_
  rw [ENNReal.tsum_mul_right]
  refine (mul_le_mul_left (h4 0) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hS₂.le, mul_assoc]

/-- The sum over the high bands. -/
private theorem sum_high (a : ℝ) (h0 : 0 < a) : ∃ S : ℝ, 0 < S ∧ ∀ N H : ℕ,
    ∑' i : ℕ, ∑' l : ℕ, ENNReal.ofReal (ew l (N + i) *
      (if H < l then (2 : ℝ) ^ (-(a * l)) else 0)) ≤ ENNReal.ofReal (S * (2 : ℝ) ^ (-(a * H))) := by
  obtain ⟨S₁, hS₁, h3⟩ := geo_sum ((2 : ℝ) ^ (-(2 : ℝ))) (by positivity) (two_rpow_lt_one two_pos)
  obtain ⟨S₂, hS₂, h4⟩ := geo_sum ((2 : ℝ) ^ (-a)) (by positivity) (two_rpow_lt_one h0)
  refine ⟨S₂ * S₁, by positivity, fun N H ↦ ?_⟩
  rw [ENNReal.tsum_comm]
  have h6 : ∀ l : ℕ, ∑' i : ℕ, ENNReal.ofReal (ew l (N + i)) ≤ ENNReal.ofReal S₁ := by
    intro l
    refine (ENNReal.tsum_comp_le_tsum_of_injective (f := fun i : ℕ ↦ N + i)
      (fun x y h ↦ by simpa using h) (fun j ↦ ENNReal.ofReal (ew l j))).trans ?_
    refine (ENNReal.tsum_le_tsum fun j ↦ ENNReal.ofReal_le_ofReal ?_).trans (h3 l)
    have h7 := ew_rpow 0 le_rfl l j
    simp only [zero_mul, neg_zero, Real.rpow_zero, mul_one, one_mul, sub_zero] at h7
    rwa [show ((l : ℤ) - j).natAbs = ((j : ℤ) - l).natAbs by omega] at h7
  have h5 : ∀ l : ℕ, ∑' i : ℕ, ENNReal.ofReal (ew l (N + i) *
      (if H < l then (2 : ℝ) ^ (-(a * l)) else 0)) ≤
      ENNReal.ofReal (((2 : ℝ) ^ (-a)) ^ ((l : ℤ) - (H : ℤ)).natAbs) *
        ENNReal.ofReal (S₁ * (2 : ℝ) ^ (-(a * H))) := by
    intro l
    by_cases hl : H < l
    · simp only [if_pos hl]
      calc _ = ∑' i : ℕ, ENNReal.ofReal (ew l (N + i)) * ENNReal.ofReal ((2 : ℝ) ^ (-(a * l))) :=
            tsum_congr fun i ↦ ENNReal.ofReal_mul (ew_nonneg _ _)
        _ ≤ ENNReal.ofReal S₁ * ENNReal.ofReal ((2 : ℝ) ^ (-(a * l))) := by
            rw [ENNReal.tsum_mul_right]
            exact mul_le_mul_left (h6 l) _
        _ = _ := by
            rw [← ENNReal.ofReal_mul hS₁.le, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hl.le
            have e : (((H + n : ℕ) : ℤ) - (H : ℤ)).natAbs = n := by push_cast; simp
            rw [e, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
            have e2 : (2 : ℝ) ^ (-(a * (H + n : ℕ))) = 2 ^ (-a * n) * 2 ^ (-(a * H)) := by
              rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
            rw [e2]; ring
    · simp [if_neg hl]
  refine (ENNReal.tsum_le_tsum h5).trans ?_
  rw [ENNReal.tsum_mul_right]
  refine (mul_le_mul_left (h4 H) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hS₂.le, mul_assoc]

/-- The difference of the Gaussian weights of two neighbouring scales. -/
private noncomputable def gd (i : ℕ) (ζ : M → ℝ) : ℝ :=
  Real.exp (-Real.pi * ((4 : ℝ)⁻¹ ^ (i + 1) * nsq ζ)) - Real.exp (-Real.pi * ((4 : ℝ)⁻¹ ^ i * nsq ζ))

private theorem gd_nonneg (i : ℕ) (ζ : M → ℝ) : 0 ≤ gd i ζ := by
  refine sub_nonneg.2 (Real.exp_le_exp.2 ?_)
  have h : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ i * nsq ζ := mul_nonneg (by positivity) (nsq_nonneg _)
  rw [pow_succ]
  nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le h]

private theorem cube_exp (v : ℝ) (hv : 0 ≤ v) :
    v ^ 3 * Real.exp (-(Real.pi * v ^ 2 / 16)) ≤ 513 := by
  have h1 : 1 + v ^ 4 / 512 ≤ Real.exp (Real.pi * v ^ 2 / 16) := by
    have h2 := Real.quadratic_le_exp_of_nonneg (x := Real.pi * v ^ 2 / 16) (by positivity)
    have h3 : v ^ 2 / 16 ≤ Real.pi * v ^ 2 / 16 := by
      have := Real.pi_gt_three
      nlinarith [sq_nonneg v]
    have h4 : (v ^ 2 / 16) ^ 2 ≤ (Real.pi * v ^ 2 / 16) ^ 2 := by gcongr
    have h5 : 0 ≤ Real.pi * v ^ 2 / 16 := by positivity
    nlinarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h6 : v ^ 3 ≤ 1 + v ^ 4 := by
    rcases le_total v 1 with h | h
    · have := pow_le_one₀ (n := 3) hv h
      have h7 : 0 ≤ v ^ 4 := by positivity
      linarith
    · have := pow_le_pow_right₀ h (show 3 ≤ 4 by norm_num)
      linarith
  nlinarith

private theorem gd_le : ∃ C : ℝ, 0 < C ∧ ∀ (l i : ℕ) (ζ : M → ℝ), ζ ∈ (band l : Set (M → ℝ)) →
    gd i ζ ≤ C * ew l i := by
  have hm : 0 ≤ dm M := Nat.cast_nonneg _
  refine ⟨Real.pi * dm M + 513, by positivity, fun l i ζ hζ ↦ ?_⟩
  obtain ⟨hz1, hz2⟩ := hζ
  have hq : 0 ≤ nsq ζ := nsq_nonneg _
  have h4 : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ i * nsq ζ := mul_nonneg (by positivity) hq
  have h4' : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ (i + 1) * nsq ζ := mul_nonneg (by positivity) hq
  have hle1 : Real.exp (-Real.pi * ((4 : ℝ)⁻¹ ^ (i + 1) * nsq ζ)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  rw [ew, mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · have h5 := Real.add_one_le_exp (-Real.pi * ((4 : ℝ)⁻¹ ^ i * nsq ζ))
    have h6 : nsq ζ ≤ dm M * (4 : ℝ) ^ l := by
      refine (nsq_le ζ).trans ?_
      have h7 : ‖ζ‖ ^ 2 ≤ ((2 : ℝ) ^ l) ^ 2 := by gcongr
      rw [← pow_mul, mul_comm l, pow_mul] at h7
      norm_num at h7
      gcongr
    calc gd i ζ ≤ Real.pi * ((4 : ℝ)⁻¹ ^ i * nsq ζ) := by unfold gd; linarith
      _ ≤ Real.pi * ((4 : ℝ)⁻¹ ^ i * (dm M * (4 : ℝ) ^ l)) := by gcongr
      _ = Real.pi * dm M * ((4 : ℝ) ^ l * (4 : ℝ)⁻¹ ^ i) := by ring
      _ ≤ _ := by gcongr; linarith
  · have h8 : gd i ζ ≤ Real.exp (-Real.pi * ((4 : ℝ)⁻¹ ^ (i + 1) * nsq ζ)) :=
      sub_le_self _ (Real.exp_pos _).le
    have h9 : 513 * ((8 : ℝ) ^ i * (8 : ℝ)⁻¹ ^ l) ≤
        (Real.pi * dm M + 513) * ((8 : ℝ) ^ i * (8 : ℝ)⁻¹ ^ l) := by
      gcongr
      have : 0 ≤ Real.pi * dm M := by positivity
      linarith
    refine (h8.trans ?_).trans h9
    rcases hz2 with rfl | hz2
    · have := one_le_pow₀ (M₀ := ℝ) (a := 8) (by norm_num) (n := i)
      rw [pow_zero, mul_one]
      linarith
    · set v : ℝ := (2 : ℝ) ^ l * (2 : ℝ)⁻¹ ^ i with hv
      have hv0 : 0 < v := by positivity
      have h10 : v ^ 2 / 16 ≤ (4 : ℝ)⁻¹ ^ (i + 1) * nsq ζ := by
        have h11 : ((2 : ℝ) ^ l) ^ 2 ≤ (2 * ‖ζ‖) ^ 2 := by gcongr
        have h12 := norm_sq_le_nsq ζ
        have h13 : ((2 : ℝ)⁻¹ ^ i) ^ 2 = (4 : ℝ)⁻¹ ^ i := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have h14 : (0 : ℝ) < (4 : ℝ)⁻¹ ^ i := by positivity
        have h17 : ((2 : ℝ) ^ l) ^ 2 ≤ 4 * nsq ζ := by nlinarith
        have h18 := mul_le_mul_of_nonneg_left h17 h14.le
        have h19 : ∀ p G n : ℝ, G * p ≤ G * (4 * n) → p * G / 16 ≤ G * 4⁻¹ * n :=
          fun p G n h ↦ by linarith
        rw [hv, mul_pow, h13, pow_succ]
        exact h19 _ _ _ h18
      have h15 := cube_exp v hv0.le
      have h16 : (8 : ℝ) ^ i * (8 : ℝ)⁻¹ ^ l = (v ^ 3)⁻¹ := by
        have e1 : ((2 : ℝ) ^ l) ^ 3 = (8 : ℝ) ^ l := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have e2 : ((2 : ℝ)⁻¹ ^ i) ^ 3 = (8 : ℝ)⁻¹ ^ i := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [hv, mul_pow, e1, e2, mul_inv, inv_pow, inv_pow, inv_inv, mul_comm]
      rw [h16, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      refine le_trans ?_ h15
      gcongr
      nlinarith [Real.pi_pos]

private theorem continuous_PAt' (A : M → κ → ℝ) : Continuous (PAt A) :=
  continuous_PAt₂.comp (Continuous.prodMk_right A)

private theorem integrable_weight (N : ℕ) : Integrable fun ζ : M → ℝ ↦
    Real.exp (-Real.pi * ((4 : ℝ)⁻¹ ^ N * nsq ζ)) := by
  have h := integrable_gauss (ι := M) (fun _ ↦ (2 : ℝ)⁻¹ ^ N) fun _ ↦ by positivity
  refine h.congr (ae_of_all _ fun ζ ↦ ?_)
  have h13 : ((2 : ℝ)⁻¹ ^ N) ^ 2 = (4 : ℝ)⁻¹ ^ N := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  simp only [mul_pow, h13, nsq, Finset.mul_sum]

private theorem integrable_product (N : ℕ) (A : M → κ → ℝ) (α ρ : Measure (κ ⊕ M → ℝ))
    [IsFiniteMeasure α] [IsFiniteMeasure ρ] : Integrable fun ζ : M → ℝ ↦
      ft α (PAt A ζ) * (starRingEnd ℂ) (ft ρ (PAt A ζ)) *
        ((Real.exp (-Real.pi * ((4 : ℝ)⁻¹ ^ N * nsq ζ)) : ℝ) : ℂ) := by
  have hc1 : Continuous fun ζ ↦ ft α (PAt A ζ) := (continuous_ft _).comp (continuous_PAt' A)
  have hc2 : Continuous fun ζ ↦ ft ρ (PAt A ζ) := (continuous_ft _).comp (continuous_PAt' A)
  have hc3 : Continuous fun ζ : M → ℝ ↦
      ((Real.exp (-Real.pi * ((4 : ℝ)⁻¹ ^ N * nsq ζ)) : ℝ) : ℂ) := by
    unfold nsq; fun_prop
  refine ((integrable_weight (M := M) N).const_mul ((α univ).toReal * (ρ univ).toReal)).mono'
    ((hc1.mul (Complex.continuous_conj.comp hc2)).mul hc3).aestronglyMeasurable
    (ae_of_all _ fun ζ ↦ ?_)
  rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  gcongr
  · exact norm_ft_le _ _
  · exact norm_ft_le _ _

/-- One step of the telescope. -/
private theorem pair_step (N : ℕ) (A : M → κ → ℝ) (α ρ : Measure (κ ⊕ M → ℝ))
    [IsFiniteMeasure α] [IsFiniteMeasure ρ] : pair N A α ρ ≤ pair (N + 1) A α ρ +
      ∫⁻ ζ, ‖ft α (PAt A ζ)‖ₑ * ‖ft ρ (PAt A ζ)‖ₑ * ENNReal.ofReal (gd N ζ) := by
  have hp : ∀ n, pair n A α ρ = ‖(((pair n A α ρ).toReal : ℝ) : ℂ)‖ₑ := fun n ↦ by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (pair_ne_top n A α ρ)]
  set p : ℂ := (((pair N A α ρ).toReal : ℝ) : ℂ) with hpd
  set q : ℂ := (((pair (N + 1) A α ρ).toReal : ℝ) : ℂ) with hqd
  have h1 : p = q + (p - q) := by ring
  rw [hp N, hp (N + 1), ← hpd, ← hqd]
  conv_lhs => rw [h1]
  refine (enorm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [hpd, hqd, pair_eq_ft, pair_eq_ft,
    ← integral_sub (integrable_product N A α ρ) (integrable_product (N + 1) A α ρ)]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun ζ ↦ le_of_eq ?_)
  have h2 : ‖((Real.exp (-Real.pi * ((4 : ℝ)⁻¹ ^ N * nsq ζ)) : ℝ) : ℂ) -
      ((Real.exp (-Real.pi * ((4 : ℝ)⁻¹ ^ (N + 1) * nsq ζ)) : ℝ) : ℂ)‖ₑ =
        ENNReal.ofReal (gd N ζ) := by
    rw [← Complex.ofReal_sub, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    congr 1
    exact abs_of_nonneg (gd_nonneg N ζ)
  rw [← mul_sub, enorm_mul, enorm_mul, RCLike.enorm_conj, h2]

private theorem pair_le_tsum (N : ℕ) (A : M → κ → ℝ) (α ρ : Measure (κ ⊕ M → ℝ))
    [IsFiniteMeasure α] [IsFiniteMeasure ρ]
    (h : Tendsto (fun N : ℕ ↦ pair N A α ρ) atTop (𝓝 0)) : pair N A α ρ ≤ ∑' i : ℕ,
      ∫⁻ ζ, ‖ft α (PAt A ζ)‖ₑ * ‖ft ρ (PAt A ζ)‖ₑ * ENNReal.ofReal (gd (N + i) ζ) := by
  set D : ℕ → ℝ≥0∞ := fun i ↦
    ∫⁻ ζ, ‖ft α (PAt A ζ)‖ₑ * ‖ft ρ (PAt A ζ)‖ₑ * ENNReal.ofReal (gd (N + i) ζ) with hD
  have h1 : ∀ n : ℕ, pair N A α ρ ≤ pair (N + n) A α ρ + ∑ i ∈ Finset.range n, D i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ?_
      rw [Finset.sum_range_succ, add_comm _ (D n), ← add_assoc]
      exact add_le_add (pair_step (N + n) A α ρ) le_rfl
  have h2 : ∀ n : ℕ, pair N A α ρ ≤ pair (N + n) A α ρ + ∑' i, D i := fun n ↦
    (h1 n).trans (add_le_add le_rfl (ENNReal.sum_le_tsum _))
  have h3 : Tendsto (fun n : ℕ ↦ pair (N + n) A α ρ + ∑' i, D i) atTop (𝓝 (0 + ∑' i, D i)) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    refine (h.comp (tendsto_add_atTop_nat N)).congr fun n ↦ ?_
    rw [Function.comp, add_comm]
  have h4 := ge_of_tendsto' h3 h2
  rwa [zero_add] at h4

/-- A weighted integral as a sum over the bands. -/
private theorem band_sum : ∃ C : ℝ, 0 < C ∧ ∀ (F : (M → ℝ) → ℝ≥0∞) (i : ℕ),
    ∫⁻ ζ, F ζ * ENNReal.ofReal (gd i ζ) ≤
      ∑' l : ℕ, ENNReal.ofReal (C * ew l i) * ∫⁻ ζ in band l, F ζ := by
  obtain ⟨C, hC, h⟩ := gd_le (M := M)
  refine ⟨C, hC, fun F i ↦ ?_⟩
  rw [← setLIntegral_univ, ← iUnion_band]
  refine (lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum fun l ↦ ?_)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (measurableSet_band l) fun ζ hζ ↦ ?_
  rw [mul_comm]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (h l i ζ hζ)) _

/-- The transform of a kernel is jointly measurable. -/
private theorem measurable_ft_kernel (σ' : Kernel (M → κ → ℝ) (κ ⊕ M → ℝ)) [IsFiniteKernel σ'] :
    Measurable fun q : (M → κ → ℝ) × (M → ℝ) ↦ ft (σ' q.1) (PAt q.1 q.2) := by
  have h1 : Continuous fun r : ((M → κ → ℝ) × (M → ℝ)) × (κ ⊕ M → ℝ) ↦
      Complex.exp (((-(2 * Real.pi * ∑ i, r.2 i * PAt r.1.1 r.1.2 i) : ℝ) : ℂ) * Complex.I) := by
    have h2 : Continuous fun r : ((M → κ → ℝ) × (M → ℝ)) × (κ ⊕ M → ℝ) ↦ PAt r.1.1 r.1.2 :=
      continuous_PAt₂.comp continuous_fst
    have h3 : ∀ i, Continuous fun r : ((M → κ → ℝ) × (M → ℝ)) × (κ ⊕ M → ℝ) ↦ PAt r.1.1 r.1.2 i :=
      fun i ↦ (continuous_apply i).comp h2
    fun_prop
  exact (StronglyMeasurable.integral_kernel_prod_right' (κ := σ'.comap Prod.fst measurable_fst)
    h1.stronglyMeasurable).measurable

/-- The Cauchy-Schwarz inequality on one band. -/
private theorem band_cs (b C θ R : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (h0 : 0 ≤ θ) (h2 : θ < dm κ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ ω : Measure (M → κ → ℝ), IsFiniteMeasure ω → ω (closedBall 0 b)ᶜ = 0 →
      Growth ω (dm M * dm κ - θ) C →
      ∀ σ' : Kernel (M → κ → ℝ) (κ ⊕ M → ℝ), IsFiniteKernel σ' →
        IsFiniteMeasure (ω.bind σ') → (ω.bind σ') (closedBall 0 R)ᶜ = 0 →
      ∀ (l : ℕ) (P Q : ℝ≥0∞), (∀ y, (ω.bind σ') (cube l y) ≤ Q) →
        (∀ᵐ A ∂ω, ∀ y, (σ' A).map (PA A) (cube l y) ≤ P) →
        (∫⁻ A, (∫⁻ ζ in band l, ‖ft (σ' A) (PAt A ζ)‖ₑ * ‖ft (ω.bind σ') (PAt A ζ)‖ₑ) ∂ω) ^ 2 ≤
          ENNReal.ofReal (C₁ * (2 : ℝ) ^ (l * (2 * dm M + θ))) * (Q * P) *
            (ω.bind σ') univ ^ 2 := by
  obtain ⟨C₁, hC₁, h1⟩ := band_test (ι := M)
  obtain ⟨C₂, hC₂, h3⟩ := band_source (M := M) (κ := κ) b C θ R hb hC h0 h2
  refine ⟨C₁ * C₂, by positivity, fun ω hω hbox hg σ' hσ hμ hμR l P Q hQ hP ↦ ?_⟩
  set μ' := ω.bind σ' with hμ'
  let f : (M → κ → ℝ) × (M → ℝ) → ℝ≥0∞ := fun q ↦ ‖ft (σ' q.1) (PAt q.1 q.2)‖ₑ
  let g : (M → κ → ℝ) × (M → ℝ) → ℝ≥0∞ := fun q ↦ ‖ft μ' (PAt q.1 q.2)‖ₑ
  have hf : Measurable f := (measurable_ft_kernel σ').enorm
  have hg' : Measurable g := ((continuous_ft μ').comp continuous_PAt₂).measurable.enorm
  have hcs := cs_lintegral (ω.prod (volume.restrict (band l : Set (M → ℝ)))) hf.aemeasurable
    hg'.aemeasurable
  have hfg : Measurable fun q ↦ f q * g q := hf.mul hg'
  have hf2 : Measurable fun q ↦ f q ^ 2 := hf.pow_const 2
  have hg2 : Measurable fun q ↦ g q ^ 2 := hg'.pow_const 2
  rw [lintegral_prod _ hfg.aemeasurable, lintegral_prod _ hf2.aemeasurable,
    lintegral_prod _ hg2.aemeasurable] at hcs
  have hw : ∫⁻ A, σ' A univ ∂ω = μ' univ :=
    (Measure.bind_apply MeasurableSet.univ σ'.measurable.aemeasurable).symm
  have hE2 : ∫⁻ A, (∫⁻ ζ in band l, f (A, ζ) ^ 2) ∂ω ≤
      ENNReal.ofReal (C₁ * 2 ^ (l * dm M)) * P * μ' univ := by
    rw [← hw, ← lintegral_const_mul _ (σ'.measurable_coe MeasurableSet.univ)]
    refine lintegral_mono_ae ?_
    filter_upwards [hP] with A hA
    have h4 := h1 ((σ' A).map (PA A)) inferInstance l P hA
    simp only [ft_map_PA] at h4
    rwa [Measure.map_apply (continuous_PA A).measurable MeasurableSet.univ, preimage_univ] at h4
  have hE1 : ∫⁻ A, (∫⁻ ζ in band l, g (A, ζ) ^ 2) ∂ω ≤
      ENNReal.ofReal (C₂ * 2 ^ (l * (dm M + θ))) * Q * μ' univ :=
    h3 ω hω hbox hg μ' hμ hμR l Q hQ
  refine (hcs.trans (mul_le_mul' hE2 hE1)).trans (le_of_eq ?_)
  have e : C₁ * C₂ * (2 : ℝ) ^ (l * (2 * dm M + θ)) =
      (C₁ * 2 ^ (l * dm M)) * (C₂ * 2 ^ (l * (dm M + θ))) := by
    have e1 : (2 : ℝ) ^ (l * (2 * dm M + θ)) = 2 ^ (l * dm M) * 2 ^ (l * (dm M + θ)) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    rw [e1]; ring
  rw [e, ENNReal.ofReal_mul (p := C₁ * 2 ^ (l * dm M)) (by positivity)]
  ring

/-- The square root of the band estimate. -/
private theorem band_root {X T w : ℝ≥0∞} {C₁ G g θ m : ℝ} (hC₁ : 0 < C₁) (hG : 0 ≤ G) (l : ℕ)
    (h : X ^ 2 ≤ ENNReal.ofReal (C₁ * (2 : ℝ) ^ (l * (2 * m + θ))) * T * w ^ 2)
    (hT : T ≤ ENNReal.ofReal (G * (2 : ℝ) ^ (-(g * l)))) :
    X ≤ ENNReal.ofReal (√C₁ * √G * (2 : ℝ) ^ (-(((g - θ) / 2 - m) * l))) * w := by
  have h1 : X ^ 2 ≤ (ENNReal.ofReal (√C₁ * √G * (2 : ℝ) ^ (-(((g - θ) / 2 - m) * l))) * w) ^ 2 := by
    refine (h.trans (mul_le_mul_left (mul_le_mul_right hT _) _)).trans (le_of_eq ?_)
    rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have e : ((2 : ℝ) ^ (-(((g - θ) / 2 - m) * l))) ^ 2 =
        2 ^ (l * (2 * m + θ)) * 2 ^ (-(g * l)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
      congr 1; push_cast; ring
    rw [mul_pow, mul_pow, Real.sq_sqrt hC₁.le, Real.sq_sqrt hG, e]
    ring
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h1

/-- The bounds of all bands together give the bound of the pairing. -/
private theorem sum_bands {C a a' K K' : ℝ} (hC : 0 < C) (hK : 0 ≤ K) (hK' : 0 ≤ K') {S S' : ℝ}
    (hS : ∀ N : ℕ, ∑' i : ℕ, ∑' l : ℕ, ENNReal.ofReal (ew l (N + i) * (2 : ℝ) ^ (-(a * l))) ≤
      ENNReal.ofReal (S * (2 : ℝ) ^ (-(a * N))))
    (hS' : ∀ N H : ℕ, ∑' i : ℕ, ∑' l : ℕ, ENNReal.ofReal (ew l (N + i) *
      (if H < l then (2 : ℝ) ^ (-(a' * l)) else 0)) ≤ ENNReal.ofReal (S' * (2 : ℝ) ^ (-(a' * H))))
    (hS0 : 0 < S) (hS0' : 0 < S') (H N : ℕ) (w : ℝ≥0∞) (X : ℕ → ℝ≥0∞)
    (h1 : ∀ l ≤ H, X l ≤ ENNReal.ofReal (K * (2 : ℝ) ^ (-(a * l))) * w)
    (h2 : ∀ l, H < l → X l ≤ ENNReal.ofReal (K' * (2 : ℝ) ^ (-(a' * l))) * w) :
    ∑' i : ℕ, ∑' l : ℕ, ENNReal.ofReal (C * ew l (N + i)) * X l ≤
      ENNReal.ofReal (C * (K * S * (2 : ℝ) ^ (-(a * N)) + K' * S' * (2 : ℝ) ^ (-(a' * H)))) * w := by
  have h3 : ∀ i l : ℕ, ENNReal.ofReal (C * ew l (N + i)) * X l ≤
      ENNReal.ofReal (C * K) * w * ENNReal.ofReal (ew l (N + i) * (2 : ℝ) ^ (-(a * l))) +
        ENNReal.ofReal (C * K') * w * ENNReal.ofReal (ew l (N + i) *
          (if H < l then (2 : ℝ) ^ (-(a' * l)) else 0)) := by
    intro i l
    have he := ew_nonneg l (N + i)
    rcases le_or_gt l H with hl | hl
    · refine le_trans ?_ (le_add_of_nonneg_right bot_le)
      refine (mul_le_mul_right (h1 l hl) _).trans (le_of_eq ?_)
      rw [mul_right_comm _ w, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2; ring
    · refine le_trans ?_ (le_add_of_nonneg_left bot_le)
      rw [if_pos hl]
      refine (mul_le_mul_right (h2 l hl) _).trans (le_of_eq ?_)
      rw [mul_right_comm _ w, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2; ring
  calc _ ≤ ∑' i : ℕ, ∑' l : ℕ, (ENNReal.ofReal (C * K) * w *
        ENNReal.ofReal (ew l (N + i) * (2 : ℝ) ^ (-(a * l))) +
        ENNReal.ofReal (C * K') * w * ENNReal.ofReal (ew l (N + i) *
          (if H < l then (2 : ℝ) ^ (-(a' * l)) else 0))) :=
        ENNReal.tsum_le_tsum fun i ↦ ENNReal.tsum_le_tsum fun l ↦ h3 i l
    _ = ENNReal.ofReal (C * K) * w * (∑' i : ℕ, ∑' l : ℕ,
          ENNReal.ofReal (ew l (N + i) * (2 : ℝ) ^ (-(a * l)))) +
        ENNReal.ofReal (C * K') * w * (∑' i : ℕ, ∑' l : ℕ, ENNReal.ofReal (ew l (N + i) *
          (if H < l then (2 : ℝ) ^ (-(a' * l)) else 0))) := by
        simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (C * K) * w * ENNReal.ofReal (S * (2 : ℝ) ^ (-(a * N))) +
        ENNReal.ofReal (C * K') * w * ENNReal.ofReal (S' * (2 : ℝ) ^ (-(a' * H))) :=
        add_le_add (mul_le_mul_right (hS N) _) (mul_le_mul_right (hS' N H) _)
    _ = _ := by
        rw [mul_right_comm _ w, mul_right_comm _ w, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← add_mul,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; ring

theorem pair_upper (b C θ R β s : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (h0 : 0 ≤ θ) (h2 : θ < dm κ)
    (hβ1 : 2 * dm M + θ < β) (hβ2 : β < 2 * dm M + 4 + θ) (hs : 2 * dm M + θ < s) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ ω : Measure (M → κ → ℝ), IsFiniteMeasure ω → ω (closedBall 0 b)ᶜ = 0 →
      Growth ω (dm M * dm κ - θ) C →
      ∀ σ' : Kernel (M → κ → ℝ) (κ ⊕ M → ℝ), (∀ A, σ' A univ ≤ 1) →
        (∀ A, σ' A (closedBall 0 R)ᶜ = 0) →
        (∀ᵐ A ∂ω, Tendsto (fun N : ℕ ↦ pair N A (σ' A) (ω.bind σ')) atTop (𝓝 0)) →
      ∀ (P Q : ℕ → ℝ≥0∞) (H : ℕ) (B B' : ℝ), 0 ≤ B → 0 ≤ B' →
        (∀ l y, (ω.bind σ') (cube l y) ≤ Q l) →
        (∀ᵐ A ∂ω, ∀ l y, (σ' A).map (PA A) (cube l y) ≤ P l) →
        (∀ l ≤ H, Q l * P l ≤ ENNReal.ofReal (B * (2 : ℝ) ^ (-(β * l)))) →
        (∀ l, H < l → Q l * P l ≤ ENNReal.ofReal (B' * (2 : ℝ) ^ (-(s * l)))) →
      ∀ N : ℕ, ∫⁻ A, pair N A (σ' A) (ω.bind σ') ∂ω ≤
        ENNReal.ofReal (C₂ * (√B * (2 : ℝ) ^ (-((β - θ) / 2 - dm M) * N) +
          √B' * (2 : ℝ) ^ (-((s - θ) / 2 - dm M) * H))) * (ω.bind σ') univ := by
  obtain ⟨C₁, hC₁, h1⟩ := band_cs (M := M) (κ := κ) b C θ R hb hC h0 h2
  obtain ⟨C₃, hC₃, h3⟩ := band_sum (M := M)
  obtain ⟨S, hS0, hS⟩ := sum_all ((β - θ) / 2 - dm M) (by linarith) (by linarith)
  obtain ⟨S', hS0', hS'⟩ := sum_high ((s - θ) / 2 - dm M) (by linarith)
  refine ⟨C₃ * √C₁ * (S + S'), by positivity, ?_⟩
  intro ω hω hbox hg σ' hσ1 hσR hlim P Q H B B' hB hB' hQ hP hl hh N
  have hσf : IsFiniteKernel σ' := ⟨⟨1, ENNReal.one_lt_top, hσ1⟩⟩
  have hμ : IsFiniteMeasure (ω.bind σ') := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ σ'.measurable.aemeasurable]
    refine (lintegral_mono hσ1).trans_lt ?_
    rw [lintegral_const, one_mul]
    exact measure_lt_top _ _
  have hμR : (ω.bind σ') (closedBall 0 R)ᶜ = 0 := by
    rw [Measure.bind_apply isClosed_closedBall.measurableSet.compl σ'.measurable.aemeasurable]
    simp [hσR]
  let F : (M → κ → ℝ) → (M → ℝ) → ℝ≥0∞ := fun A ζ ↦
    ‖ft (σ' A) (PAt A ζ)‖ₑ * ‖ft (ω.bind σ') (PAt A ζ)‖ₑ
  have hF : Measurable fun q : (M → κ → ℝ) × (M → ℝ) ↦ F q.1 q.2 :=
    (measurable_ft_kernel σ').enorm.mul
      ((continuous_ft (ω.bind σ')).comp continuous_PAt₂).measurable.enorm
  have hFm : ∀ l : ℕ, Measurable fun A ↦ ∫⁻ ζ in band l, F A ζ := fun l ↦
    Measurable.lintegral_prod_right' (ν := volume.restrict (band l : Set (M → ℝ))) hF
  let X : ℕ → ℝ≥0∞ := fun l ↦ ∫⁻ A, (∫⁻ ζ in band l, F A ζ) ∂ω
  have hX : ∀ l, X l ^ 2 ≤ ENNReal.ofReal (C₁ * (2 : ℝ) ^ (l * (2 * dm M + θ))) * (Q l * P l) *
      (ω.bind σ') univ ^ 2 := fun l ↦
    h1 ω hω hbox hg σ' hσf hμ hμR l (P l) (Q l) (hQ l) (hP.mono fun A hA ↦ hA l)
  have hstep : ∫⁻ A, pair N A (σ' A) (ω.bind σ') ∂ω ≤
      ∑' i : ℕ, ∑' l : ℕ, ENNReal.ofReal (C₃ * ew l (N + i)) * X l := by
    calc _ ≤ ∫⁻ A, ∑' i : ℕ, ∑' l : ℕ,
          ENNReal.ofReal (C₃ * ew l (N + i)) * (∫⁻ ζ in band l, F A ζ) ∂ω := by
          refine lintegral_mono_ae ?_
          filter_upwards [hlim] with A hA
          exact (pair_le_tsum N A (σ' A) (ω.bind σ') hA).trans
            (ENNReal.tsum_le_tsum fun i ↦ h3 (F A) (N + i))
      _ = _ := by
          rw [lintegral_tsum fun i ↦
            (Measurable.tsum fun l ↦ (hFm l).const_mul _).aemeasurable]
          refine tsum_congr fun i ↦ ?_
          rw [lintegral_tsum fun l ↦ ((hFm l).const_mul _).aemeasurable]
          exact tsum_congr fun l ↦ lintegral_const_mul _ (hFm l)
  have hfin := sum_bands (K := √C₁ * √B) (K' := √C₁ * √B') hC₃ (by positivity) (by positivity) hS hS'
    hS0 hS0' H N ((ω.bind σ') univ) X (fun l hlH ↦ band_root hC₁ hB l (hX l) (hl l hlH))
    (fun l hlH ↦ band_root hC₁ hB' l (hX l) (hh l hlH))
  refine (hstep.trans hfin).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  rw [neg_mul, neg_mul]
  have e1 : 0 ≤ C₃ * √C₁ * (√B * (2 : ℝ) ^ (-(((β - θ) / 2 - dm M) * N))) * S' := by positivity
  have e2 : 0 ≤ C₃ * √C₁ * (√B' * (2 : ℝ) ^ (-(((s - θ) / 2 - dm M) * H))) * S := by positivity
  linarith

end NullSec
