-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.SliceDefs

/-!
# The sets on which the slices have a ball bound

Summation of the energies over dyadic scales.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

private theorem msq_le_norm (X : M → I → ℝ) : msq X ≤ dm M * dm I * ‖X‖ ^ 2 := by
  have h : ∀ a i, X a i ^ 2 ≤ ‖X‖ ^ 2 := fun a i ↦ by
    have h1 : |X a i| ≤ ‖X‖ := (norm_le_pi_norm (X a) i).trans (norm_le_pi_norm X a)
    calc X a i ^ 2 = |X a i| ^ 2 := (sq_abs _).symm
      _ ≤ ‖X‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h2 : ∀ a ∈ Finset.univ, ∑ i, X a i ^ 2 ≤ dm I * ‖X‖ ^ 2 := fun a _ ↦ by
    simpa [dm] using Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ ↦ h a i
  calc msq X ≤ Finset.univ.card • (dm I * ‖X‖ ^ 2) := Finset.sum_le_card_nsmul Finset.univ _ _ h2
    _ = _ := by rw [nsmul_eq_mul, Finset.card_univ, mul_assoc]

/-- The mass of a ball around the second point. -/
private noncomputable def bm {T : Type*} [MeasurableSpace T] (κD : Kernel T (M → I → ℝ)) (i : ℕ)
    (q : T × (M → I → ℝ)) : ℝ≥0∞ := κD q.1 (closedBall q.2 ((2 : ℝ)⁻¹ ^ i))

private theorem measurable_bm {T : Type*} [MeasurableSpace T] (κD : Kernel T (M → I → ℝ))
    [IsSFiniteKernel κD] (i : ℕ) : Measurable (bm κD i) := by
  have h1 : MeasurableSet {p : (T × (M → I → ℝ)) × (M → I → ℝ) | dist p.2 p.1.2 ≤ (2 : ℝ)⁻¹ ^ i} :=
    measurableSet_le (measurable_snd.dist (measurable_snd.comp measurable_fst)) measurable_const
  exact Kernel.measurable_kernel_prodMk_left
    (κ := κD.comap (Prod.fst : T × (M → I → ℝ) → T) measurable_fst) h1

theorem slice_sets {T : Type*} [MeasurableSpace T] (e e' C₁ : ℝ) (he : 0 ≤ e) (hee : e < e')
    (κD : Kernel T (M → I → ℝ)) (hfin : ∀ p, IsFiniteMeasure (κD p)) [IsSFiniteKernel κD] :
    ∃ G : ℕ → Set (T × (M → I → ℝ)), (∀ N, MeasurableSet (G N)) ∧ Monotone G ∧
      (∀ N p X u, 0 < u → u ≤ 1 → κD p ({X' | (p, X') ∈ G N} ∩ closedBall X u) ≤
        ENNReal.ofReal (N * u ^ e)) ∧
      ∀ lam : Measure T, (∀ i : ℕ, ∫⁻ p, ∫⁻ X, ∫⁻ X',
          ENNReal.ofReal (Real.exp (-Real.pi * msq (X - X') / ((2 : ℝ)⁻¹ ^ i) ^ 2))
            ∂(κD p) ∂(κD p) ∂lam ≤ ENNReal.ofReal (C₁ * ((2 : ℝ)⁻¹ ^ i) ^ e')) →
        ∀ᵐ p ∂lam, κD p {X | ∀ N, (p, X) ∉ G N} = 0 := by
  have h4e : (0 : ℝ) < 4 ^ e := by positivity
  set c₀ : ℝ := 4 ^ e with hc₀
  have hc1 : 1 ≤ c₀ := Real.one_le_rpow (by norm_num) he
  let G : ℕ → Set (T × (M → I → ℝ)) := fun N ↦
    {q | κD q.1 univ ≤ ENNReal.ofReal (N / c₀)} ∩
      ⋂ i : ℕ, {q | bm κD i q ≤ ENNReal.ofReal (N / c₀ * ((2 : ℝ)⁻¹ ^ i) ^ e)}
  refine ⟨G, fun N ↦ ?_, fun N N' hN q hq ↦ ?_, fun N p X u hu hu1 ↦ ?_, fun lam hlam ↦ ?_⟩
  · exact (measurableSet_le ((κD.measurable_coe MeasurableSet.univ).comp measurable_fst)
      measurable_const).inter (MeasurableSet.iInter fun i ↦
        measurableSet_le (measurable_bm κD i) measurable_const)
  · have hN' : (N : ℝ) ≤ N' := by exact_mod_cast hN
    refine ⟨le_trans hq.1 (ENNReal.ofReal_le_ofReal (by gcongr)), mem_iInter.2 fun i ↦ ?_⟩
    exact le_trans (mem_iInter.1 hq.2 i) (ENNReal.ofReal_le_ofReal (by gcongr))
  · rcases ({X' | (p, X') ∈ G N} ∩ closedBall X u).eq_empty_or_nonempty with h | ⟨X', hX', hX2⟩
    · rw [h, measure_empty]; exact bot_le
    · rcases le_or_gt (2 * u) 1 with h2 | h2
      · -- a dyadic radius near `2u`
        have h3 : 1 ≤ (2 * u)⁻¹ := (one_le_inv₀ (by positivity)).2 h2
        obtain ⟨i, hi1, hi2⟩ := exists_nat_pow_near h3 one_lt_two
        have h4 : 2 * u ≤ (2 : ℝ)⁻¹ ^ i := by
          rw [inv_pow]
          exact (le_inv_comm₀ (by positivity) (by positivity)).1 hi1
        have h5 : (2 : ℝ)⁻¹ ^ i ≤ 4 * u := by
          have h6 : ((2 : ℝ) ^ (i + 1))⁻¹ ≤ 2 * u := (inv_le_comm₀ (by positivity)
            (by positivity)).1 hi2.le
          rw [inv_pow]
          rw [pow_succ, mul_inv] at h6
          linarith
        have h7 : closedBall X u ⊆ closedBall X' ((2 : ℝ)⁻¹ ^ i) :=
          closedBall_subset_closedBall' (by rw [mem_closedBall, dist_comm] at hX2; linarith)
        refine (measure_mono (inter_subset_right.trans h7)).trans
          ((mem_iInter.1 hX'.2 i).trans (ENNReal.ofReal_le_ofReal ?_))
        calc (N : ℝ) / c₀ * ((2 : ℝ)⁻¹ ^ i) ^ e ≤ N / c₀ * (4 * u) ^ e := by gcongr
          _ = _ := by
              rw [Real.mul_rpow (by norm_num) hu.le, ← hc₀]
              field_simp
      · refine (measure_mono (subset_univ _)).trans (hX'.1.trans (ENNReal.ofReal_le_ofReal ?_))
        have h3 : 1 ≤ c₀ * u ^ e := by
          rw [hc₀, ← Real.mul_rpow (by norm_num) hu.le]
          exact Real.one_le_rpow (by linarith) he
        calc (N : ℝ) / c₀ ≤ N / c₀ * (c₀ * u ^ e) := le_mul_of_one_le_right (by positivity) h3
          _ = _ := by field_simp
  · -- almost every point lies in one of the sets
    set w : ℕ → ℝ := fun i ↦ ((2 : ℝ) ^ e) ^ i with hw
    set c : ℝ := Real.exp (Real.pi * (dm M * dm I)) with hc
    have hterm : ∀ i : ℕ, ∫⁻ p, ∫⁻ X, bm κD i (p, X) ∂(κD p) ∂lam ≤
        ENNReal.ofReal c * ENNReal.ofReal (C₁ * ((2 : ℝ)⁻¹ ^ i) ^ e') := by
      intro i
      refine le_trans ?_ (mul_le_mul_right (hlam i) _)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun p ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun X ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hs : (0 : ℝ) < (2 : ℝ)⁻¹ ^ i := by positivity
      calc bm κD i (p, X) = ∫⁻ _ in closedBall X ((2 : ℝ)⁻¹ ^ i), 1 ∂(κD p) :=
            (setLIntegral_one _).symm
        _ ≤ _ := by
          refine (setLIntegral_mono' measurableSet_closedBall fun X' hX' ↦ ?_).trans
            (setLIntegral_le_lintegral _ _)
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
          have h1 : ‖X - X'‖ ≤ (2 : ℝ)⁻¹ ^ i := by rwa [← dist_eq_norm, dist_comm]
          have h2 : msq (X - X') / ((2 : ℝ)⁻¹ ^ i) ^ 2 ≤ dm M * dm I := by
            rw [div_le_iff₀ (by positivity)]
            exact (msq_le_norm _).trans (by gcongr)
          rw [mul_div_assoc]
          nlinarith [Real.pi_pos]
    set q : ℝ := (2 : ℝ) ^ (e - e') with hq
    have hq0 : 0 < q := by positivity
    have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have hsum : ∫⁻ p, ∫⁻ X, ∑' i, ENNReal.ofReal (w i) * bm κD i (p, X) ∂(κD p) ∂lam ≠ ∞ := by
      have hbm : ∀ i, Measurable (bm κD i) := measurable_bm κD
      have h1 : ∀ p, ∫⁻ X, ∑' i, ENNReal.ofReal (w i) * bm κD i (p, X) ∂(κD p) =
          ∑' i, ENNReal.ofReal (w i) * ∫⁻ X, bm κD i (p, X) ∂(κD p) := fun p ↦ by
        have h2 : ∀ i, AEMeasurable (fun X ↦ ENNReal.ofReal (w i) * bm κD i (p, X)) (κD p) :=
          fun i ↦ (((hbm i).comp measurable_prodMk_left).const_mul _).aemeasurable
        rw [lintegral_tsum h2]
        exact tsum_congr fun i ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      have h3 : ∀ i, AEMeasurable (fun p ↦ ENNReal.ofReal (w i) *
          ∫⁻ X, bm κD i (p, X) ∂(κD p)) lam := fun i ↦
        ((Measurable.lintegral_kernel_prod_right' (hbm i)).const_mul _).aemeasurable
      simp only [h1]
      rw [lintegral_tsum h3]
      have h4 : ∑' i : ℕ, ∫⁻ p, ENNReal.ofReal (w i) * ∫⁻ X, bm κD i (p, X) ∂(κD p) ∂lam ≤
          ∑' i : ℕ, ENNReal.ofReal (c * |C₁| * q ^ i) := by
        refine ENNReal.tsum_le_tsum fun i ↦ ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (mul_le_mul_right (hterm i) _).trans ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h5 : ((2 : ℝ)⁻¹ ^ i) ^ e' = ((2 : ℝ) ^ (-e')) ^ i := by
          rw [← Real.rpow_pow_comm (by norm_num), Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le]
        have h6 : q ^ i = w i * ((2 : ℝ) ^ (-e')) ^ i := by
          rw [hq, sub_eq_add_neg, Real.rpow_add two_pos, mul_pow]
        rw [h5, h6]
        calc w i * (c * (C₁ * ((2 : ℝ) ^ (-e')) ^ i)) ≤ w i * (c * (|C₁| * ((2 : ℝ) ^ (-e')) ^ i)) := by
              gcongr; exact le_abs_self C₁
          _ = _ := by ring
      refine ne_top_of_le_ne_top ?_ h4
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity)
        ((summable_geometric_of_lt_one hq0.le hq1).mul_left _)]
      exact ENNReal.ofReal_ne_top
    have hm1 : Measurable fun x : T × (M → I → ℝ) ↦ ∑' i, ENNReal.ofReal (w i) * bm κD i x :=
      Measurable.tsum fun i ↦ (measurable_bm κD i).const_mul _
    have hae := ae_lt_top (Measurable.lintegral_kernel_prod_right' hm1) hsum
    filter_upwards [hae] with p hp
    have hae2 := ae_lt_top (hm1.comp (measurable_prodMk_left (x := p))) hp.ne
    refine measure_mono_null (fun X hX ↦ ?_) (ae_iff.1 hae2)
    intro hlt
    have hfp := hfin p
    set S : ℝ≥0∞ := ∑' i, ENNReal.ofReal (w i) * bm κD i (p, X) with hS
    have hSt : S < ∞ := hlt
    obtain ⟨N, hN⟩ := exists_nat_ge (c₀ * ((κD p univ).toReal + S.toReal))
    have hN1 : (κD p univ).toReal + S.toReal ≤ N / c₀ := by
      rw [le_div_iff₀ h4e, mul_comm]; exact hN
    refine hX N ⟨?_, mem_iInter.2 fun i ↦ ?_⟩
    · change κD p univ ≤ _
      rw [← ENNReal.ofReal_toReal (measure_ne_top (κD p) univ)]
      exact ENNReal.ofReal_le_ofReal
        (le_trans (le_add_of_nonneg_right ENNReal.toReal_nonneg) hN1)
    · have h1 : ENNReal.ofReal (w i) * bm κD i (p, X) ≤ S :=
        ENNReal.le_tsum (f := fun i ↦ ENNReal.ofReal (w i) * bm κD i (p, X)) i
      have hwi : 0 < w i := by positivity
      have h2 : bm κD i (p, X) ≤ ENNReal.ofReal ((w i)⁻¹ * S.toReal) := by
        calc bm κD i (p, X) = ENNReal.ofReal ((w i)⁻¹) * (ENNReal.ofReal (w i) * bm κD i (p, X)) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hwi.ne',
                ENNReal.ofReal_one, one_mul]
          _ ≤ ENNReal.ofReal ((w i)⁻¹) * S := by gcongr
          _ = _ := by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hSt.ne]
      refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
      have h3 : (w i)⁻¹ = ((2 : ℝ)⁻¹ ^ i) ^ e := by
        rw [hw, ← Real.rpow_pow_comm (by norm_num), Real.inv_rpow two_pos.le, inv_pow]
      rw [h3, mul_comm]
      gcongr
      exact le_trans (le_add_of_nonneg_left ENNReal.toReal_nonneg) hN1

end NullSec
