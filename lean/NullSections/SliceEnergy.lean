-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Strip
public import NullSections.Energy
public import NullSections.SliceTools

/-!
# The averaged energy of the slices

Averaging over `Q` on the Fourier side.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

/-- Both blocks of the slice as one vector. -/
private def vec (Q : I → L → ℝ) (A : M → I ⊕ L → ℝ) : (M × I) ⊕ (M × L) → ℝ :=
  Sum.elim (unc (fstC A)) (unc (shB A Q))

private theorem continuous_vec : Continuous fun p : (I → L → ℝ) × (M → I ⊕ L → ℝ) ↦ vec p.1 p.2 := by
  refine continuous_pi fun i ↦ ?_
  cases i with
  | inl i => exact (continuous_apply i).comp (continuous_unc.comp (continuous_fstC.comp continuous_snd))
  | inr i =>
    exact (continuous_apply i).comp (continuous_unc.comp (continuous_shB.comp continuous_swap))

private theorem measurable_vec (Q : I → L → ℝ) : Measurable (vec Q : (M → I ⊕ L → ℝ) → _) :=
  (continuous_vec.comp (Continuous.prodMk_right Q)).measurable

/-- The frequency that belongs to a frequency of the slice. -/
private def tw (Q : I → L → ℝ) (H : M × L → ℝ) : M × I → ℝ := fun p ↦ ∑ l, H (p.1, l) * Q p.2 l

private theorem vec_dot (Q : I → L → ℝ) (A : M → I ⊕ L → ℝ) (X : M × I → ℝ) (H : M × L → ℝ) :
    ∑ i, vec Q A i * (Sum.elim X H : (M × I) ⊕ (M × L) → ℝ) i =
      ∑ i, vec 0 A i * (Sum.elim (X + tw Q H) H : (M × I) ⊕ (M × L) → ℝ) i := by
  simp only [vec, unc, fstC, shB, tw, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.add_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, mul_add, add_mul,
    Finset.sum_add_distrib]
  have h : ∑ p : M × L, (∑ i, A p.1 (Sum.inl i) * Q i p.2) * H p =
      ∑ p : M × I, A p.1 (Sum.inl p.2) * ∑ l, H (p.1, l) * Q p.2 l := by
    simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [h]
  ring

private theorem ft_vec (ω : Measure (M → I ⊕ L → ℝ)) (Q : I → L → ℝ) (X : M × I → ℝ)
    (H : M × L → ℝ) : ft (ω.map (vec Q)) (Sum.elim X H) =
      ft (ω.map (vec 0)) (Sum.elim (X + tw Q H) H) := by
  rw [ft_map' ω _ (measurable_vec Q), ft_map' ω _ (measurable_vec 0)]
  simp only [vec_dot Q]

private theorem continuous_dot' (h : L → ℝ) :
    Continuous fun D : L → I → ℝ ↦ fun i ↦ ∑ l, D l i * h l := by fun_prop

/-- The Gaussian in one row, integrated over the slices. -/
private theorem row_bound : ∃ C : ℝ, 0 < C ∧ ∀ (h : L → ℝ) (x : I → ℝ) (u : ℝ), h ≠ 0 → 0 < u →
    ∫⁻ Q in closedBall (0 : I → L → ℝ) 1,
      ENNReal.ofReal (Real.exp (-Real.pi * (u ^ 2 * ∑ i, (x i - ∑ l, h l * Q i l) ^ 2))) ≤
        ENNReal.ofReal (C * (u * ‖h‖) ^ (-dm I)) := by
  obtain ⟨C, hC, h0⟩ := lintegral_dot_le (ι := L) (L := I) 1 one_pos
  refine ⟨C, hC, fun h x u hh hu ↦ ?_⟩
  have hhn : 0 < ‖h‖ := norm_pos_iff.2 hh
  let Ψ : (I → ℝ) → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (Real.exp (-Real.pi * (u ^ 2 * ∑ i, (x i - y i) ^ 2)))
  have hΨ : Measurable Ψ := by simp only [Ψ]; fun_prop
  -- transpose the matrix
  have htr : ∫⁻ Q in closedBall (0 : I → L → ℝ) 1, Ψ (fun i ↦ ∑ l, h l * Q i l) =
      ∫⁻ D in closedBall (0 : L → I → ℝ) 1, Ψ (fun i ↦ ∑ l, D l i * h l) := by
    let T : (I → L → ℝ) → L → I → ℝ := fun Q l i ↦ Q i l
    have hTc : Continuous T := by simp only [T]; fun_prop
    have hTmp : MeasurePreserving T := by
      have h1 := mp_unc (M := I) (L := L)
      have h2 := mp_unc (M := L) (L := I)
      refine ⟨hTc.measurable, ?_⟩
      have h3 := volume_measurePreserving_piCongrLeft (fun _ : L × I ↦ ℝ) (Equiv.prodComm I L)
      have h4 : (unc : (L → I → ℝ) → _) ∘ T =
          (MeasurableEquiv.piCongrLeft (fun _ : L × I ↦ ℝ) (Equiv.prodComm I L)) ∘ unc := by
        funext Q p
        obtain ⟨q, rfl⟩ := (Equiv.prodComm I L).surjective p
        simp only [Function.comp]
        rw [MeasurableEquiv.piCongrLeft_apply_apply]
        rfl
      have h5 : ((volume : Measure (I → L → ℝ)).map T).map unc =
          (volume : Measure (L → I → ℝ)).map unc := by
        rw [Measure.map_map continuous_unc.measurable hTc.measurable, h4,
          ← Measure.map_map (MeasurableEquiv.measurable _) continuous_unc.measurable, h1.map_eq,
          h3.map_eq, h2.map_eq]
      have h6 := congrArg (Measure.map (MeasurableEquiv.curry L I ℝ)) h5
      have h7 : (MeasurableEquiv.curry L I ℝ) ∘ unc = (id : (L → I → ℝ) → _) := rfl
      rw [Measure.map_map (MeasurableEquiv.measurable _) continuous_unc.measurable,
        Measure.map_map (MeasurableEquiv.measurable _) continuous_unc.measurable, h7,
        Measure.map_id, Measure.map_id] at h6
      exact h6
    have hpre : T ⁻¹' (closedBall 0 1) = closedBall 0 1 := by
      ext Q
      simp only [mem_preimage, mem_closedBall_zero_iff]
      constructor
      · intro hQ
        exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦
          (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l ↦
            ((norm_le_pi_norm (T Q l) i).trans (norm_le_pi_norm (T Q) l)).trans hQ
      · intro hQ
        exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l ↦
          (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦
            ((norm_le_pi_norm (Q i) l).trans (norm_le_pi_norm Q i)).trans hQ
    have hf : Measurable fun D : L → I → ℝ ↦ Ψ (fun i ↦ ∑ l, D l i * h l) :=
      hΨ.comp (continuous_dot' h).measurable
    have h8 := hTmp.setLIntegral_comp_preimage (s := closedBall 0 1) measurableSet_closedBall hf
    rw [hpre] at h8
    rw [← h8]
    refine lintegral_congr fun Q ↦ ?_
    simp only [T, mul_comm]
  change ∫⁻ Q in closedBall (0 : I → L → ℝ) 1, Ψ (fun i ↦ ∑ l, h l * Q i l) ≤ _
  rw [htr]
  refine (h0 h hh Ψ hΨ).trans ?_
  have hint : ∫⁻ y, Ψ y = ENNReal.ofReal ((u⁻¹) ^ Fintype.card I) := by
    have hu' : (0 : ℝ) < u⁻¹ := inv_pos.2 hu
    have e1 := lintegral_affine x hu' Ψ
    have e2 : ∀ y : I → ℝ, Ψ (x + u⁻¹ • y) = ENNReal.ofReal (Real.exp (-Real.pi * nsq y)) := by
      intro y
      simp only [Ψ, nsq, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine congrArg (fun r : ℝ ↦ ENNReal.ofReal (Real.exp r)) (Finset.sum_congr rfl fun i _ ↦ ?_)
      field_simp
      ring
    have e3 : ∫⁻ e : I → ℝ, ENNReal.ofReal (Real.exp (-Real.pi * nsq e)) = 1 := by
      have h1 := energy_map (ι := I) (Measure.dirac ()) (fun _ ↦ (0 : I → ℝ)) measurable_const 1
        one_pos
      have h2 : ∀ ξ : I → ℝ, ‖ft ((Measure.dirac ()).map fun _ ↦ (0 : I → ℝ)) ξ‖ₑ = 1 := fun ξ ↦ by
        rw [ft_map' _ _ measurable_const]
        simp
      simp only [h2, one_pow, one_mul, lintegral_dirac, sub_self] at h1
      rw [show (fun e : I → ℝ ↦ ENNReal.ofReal (Real.exp (-Real.pi * nsq e))) =
        fun ξ ↦ ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, ξ i ^ 2)) from rfl, h1]
      simp [nsq]
    simp only [e2, e3] at e1
    have h9 : (0 : ℝ) < (u⁻¹) ^ Fintype.card I := by positivity
    calc ∫⁻ y, Ψ y = ENNReal.ofReal ((u⁻¹) ^ Fintype.card I) *
          (ENNReal.ofReal (((u⁻¹) ^ Fintype.card I)⁻¹) * ∫⁻ y, Ψ y) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul h9.le, mul_inv_cancel₀ h9.ne', ENNReal.ofReal_one,
            one_mul]
      _ = _ := by rw [← e1, mul_one]
  calc _ ≤ ENNReal.ofReal (C * ‖h‖ ^ (-dm I)) * ∫⁻ y, Ψ y :=
        mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    _ = _ := by
        rw [hint, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.mul_rpow hu.le hhn.le, Real.rpow_neg hu.le, Real.rpow_natCast, inv_pow]
        ring

/-- The Gaussian of the shifted frequency, integrated over the slices. -/
private theorem slice_weight : ∃ C : ℝ, 0 < C ∧ ∀ (X : M × I → ℝ) (H : M × L → ℝ) (u : ℝ),
    0 < u → ∫⁻ Q in closedBall (0 : I → L → ℝ) 1,
      ENNReal.ofReal (Real.exp (-Real.pi * (u ^ 2 * nsq (X - tw Q H)))) ≤
        ENNReal.ofReal (C * (1 + u * ‖(Sum.elim X H : (M × I) ⊕ (M × L) → ℝ)‖) ^ (-dm I)) := by
  obtain ⟨C₀, hC₀, h0⟩ := row_bound (I := I) (L := L)
  set V : ℝ := (volume (closedBall (0 : I → L → ℝ) 1)).toReal with hV
  have hVe : volume (closedBall (0 : I → L → ℝ) 1) = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal (isCompact_closedBall _ _).measure_lt_top.ne).symm
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set q : ℝ := dm I with hq
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  set c : ℝ := 2 * (dm L + 1) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨n, hn⟩ := exists_nat_ge q
  -- the Gaussian beats the power
  have hgauss : ∀ y : ℝ, 0 ≤ y → Real.exp (-Real.pi * (y ^ 2 / 4)) ≤
      n.factorial * Real.exp 2 * (1 + y) ^ (-q) := by
    intro y hy
    have h1 : (1 + y) ^ q ≤ (1 + y) ^ n := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hn
    have h2 : (1 + y) ^ n ≤ n.factorial * Real.exp (1 + y) := by
      have := Real.pow_div_factorial_le_exp (1 + y) (by linarith) n
      rwa [div_le_iff₀' (by positivity)] at this
    have h3 : Real.exp (-Real.pi * (y ^ 2 / 4)) * Real.exp (1 + y) ≤ Real.exp 2 := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [Real.pi_gt_three, sq_nonneg (y - 2), sq_nonneg y]
    have h4 : 0 < (1 + y) ^ q := by positivity
    rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ h4]
    calc Real.exp (-Real.pi * (y ^ 2 / 4)) * (1 + y) ^ q
        ≤ Real.exp (-Real.pi * (y ^ 2 / 4)) * (n.factorial * Real.exp (1 + y)) := by
          gcongr; exact h1.trans h2
      _ = n.factorial * (Real.exp (-Real.pi * (y ^ 2 / 4)) * Real.exp (1 + y)) := by ring
      _ ≤ _ := by gcongr
  set C₁ : ℝ := V * (n.factorial * Real.exp 2) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨V * 2 ^ q + C₁ + C₀ * (2 * c) ^ q + 1, by positivity, fun X H u hu ↦ ?_⟩
  set N : ℝ := ‖(Sum.elim X H : (M × I) ⊕ (M × L) → ℝ)‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  have huN : 0 ≤ u * N := by positivity
  have hle1 : ∀ Q : I → L → ℝ, Real.exp (-Real.pi * (u ^ 2 * nsq (X - tw Q H))) ≤ 1 := fun Q ↦ by
    refine Real.exp_le_one_iff.2 ?_
    have : 0 ≤ u ^ 2 * nsq (X - tw Q H) := mul_nonneg (sq_nonneg _) (nsq_nonneg _)
    nlinarith [Real.pi_pos]
  have hHN : ‖H‖ ≤ N := (pi_norm_le_iff_of_nonneg hN0).2 fun p ↦
    norm_le_pi_norm (Sum.elim X H : (M × I) ⊕ (M × L) → ℝ) (Sum.inr p)
  have hpos1 : 0 ≤ V * 2 ^ q := by positivity
  have hpos3 : 0 ≤ C₀ * (2 * c) ^ q := by positivity
  have hconst : ∀ K : ℝ, 0 ≤ K → (∀ Q ∈ closedBall (0 : I → L → ℝ) 1,
      Real.exp (-Real.pi * (u ^ 2 * nsq (X - tw Q H))) ≤ K) →
      ∫⁻ Q in closedBall (0 : I → L → ℝ) 1,
        ENNReal.ofReal (Real.exp (-Real.pi * (u ^ 2 * nsq (X - tw Q H)))) ≤
        ENNReal.ofReal (K * V) := fun K hK h ↦ by
    calc _ ≤ ∫⁻ _ in closedBall (0 : I → L → ℝ) 1, ENNReal.ofReal K :=
          setLIntegral_mono' measurableSet_closedBall fun Q hQ ↦ ENNReal.ofReal_le_ofReal (h Q hQ)
      _ = _ := by rw [setLIntegral_const, hVe, ← ENNReal.ofReal_mul hK]
  rcases le_total (u * N) 1 with h1 | h1
  · refine (hconst 1 zero_le_one fun Q _ ↦ hle1 Q).trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : (2 : ℝ) ^ (-q) ≤ (1 + u * N) ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    calc 1 * V = V * 2 ^ q * 2 ^ (-q) := by
          rw [mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]; ring
      _ ≤ V * 2 ^ q * (1 + u * N) ^ (-q) := by gcongr
      _ ≤ _ := by gcongr; linarith
  have hNpos : 0 < N := by
    by_contra hh
    have : N = 0 := le_antisymm (not_lt.1 hh) hN0
    rw [this, mul_zero] at h1; linarith
  rcases le_or_gt (c * ‖H‖) N with h2 | h2
  · -- the first block dominates
    have hXN : N = ‖X‖ := by
      refine le_antisymm ?_ ((pi_norm_le_iff_of_nonneg hN0).2 fun p ↦
        norm_le_pi_norm (Sum.elim X H : (M × I) ⊕ (M × L) → ℝ) (Sum.inl p))
      have h3 : ‖H‖ ≤ N / 2 := by
        have : 2 * ‖H‖ ≤ c * ‖H‖ := by
          gcongr; rw [hc]; linarith [show (0 : ℝ) ≤ dm L from Nat.cast_nonneg _]
        linarith
      by_contra h4
      have h5 : N ≤ max ‖X‖ (N / 2) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p ↦ by
        cases p with
        | inl p => exact (norm_le_pi_norm X p).trans (le_max_left _ _)
        | inr p => exact ((norm_le_pi_norm H p).trans h3).trans (le_max_right _ _)
      rcases le_max_iff.1 h5 with h6 | h6
      · exact h4 h6
      · linarith
    have hfar : ∀ Q ∈ closedBall (0 : I → L → ℝ) 1, N / 2 ≤ ‖X - tw Q H‖ := by
      intro Q hQ
      rw [mem_closedBall_zero_iff] at hQ
      have h3 : ‖tw Q H‖ ≤ dm L * ‖H‖ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p ↦ (norm_sum_le _ _).trans ?_
        have h4 : ∀ l ∈ Finset.univ, ‖H (p.1, l) * Q p.2 l‖ ≤ ‖H‖ := fun l _ ↦ by
          rw [norm_mul]
          calc _ ≤ ‖H‖ * 1 := mul_le_mul (norm_le_pi_norm H _)
                (((norm_le_pi_norm (Q p.2) l).trans (norm_le_pi_norm Q p.2)).trans hQ)
                (norm_nonneg _) (norm_nonneg _)
            _ = _ := mul_one _
        simpa [dm] using Finset.sum_le_card_nsmul Finset.univ _ _ h4
      have h5 : dm L * ‖H‖ ≤ N / 2 := by rw [hc] at h2; nlinarith [norm_nonneg H]
      have h6 := norm_sub_norm_le X (tw Q H)
      rw [← hXN] at h6
      linarith
    refine (hconst (n.factorial * Real.exp 2 * (1 + u * N) ^ (-q)) (by positivity)
      fun Q hQ ↦ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · refine le_trans (Real.exp_le_exp.2 ?_) (hgauss (u * N) huN)
      have h3 : (N / 2) ^ 2 ≤ nsq (X - tw Q H) :=
        (pow_le_pow_left₀ (by positivity) (hfar Q hQ) 2).trans (norm_sq_le_nsq _)
      have h4 : (u * N) ^ 2 / 4 ≤ u ^ 2 * nsq (X - tw Q H) := by
        calc (u * N) ^ 2 / 4 = u ^ 2 * (N / 2) ^ 2 := by ring
          _ ≤ _ := by gcongr
      nlinarith [Real.pi_pos]
    · calc _ = C₁ * (1 + u * N) ^ (-q) := by rw [hC₁]; ring
        _ ≤ _ := by gcongr; linarith
  · -- some row of the second block is large
    have hHp : 0 < ‖H‖ := by
      by_contra hh
      have : ‖H‖ = 0 := le_antisymm (not_lt.1 hh) (norm_nonneg _)
      rw [this, mul_zero] at h2; linarith
    have hne : Nonempty (M × L) := by
      by_contra hh
      rw [not_nonempty_iff] at hh
      exact hHp.ne' (by rw [Subsingleton.elim H 0, norm_zero])
    obtain ⟨p, hp⟩ := Finite.exists_max fun p ↦ ‖H p‖
    have hpn : ‖H‖ = ‖H p‖ :=
      le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hp) (norm_le_pi_norm H p)
    set hr : L → ℝ := fun l ↦ H (p.1, l) with hhr
    have hhrn : ‖H‖ ≤ ‖hr‖ := hpn.le.trans (norm_le_pi_norm hr p.2)
    have hhr0 : hr ≠ 0 := norm_pos_iff.1 (hHp.trans_le hhrn)
    have hrow : ∀ Q : I → L → ℝ,
        ∑ i, (X (p.1, i) - ∑ l, hr l * Q i l) ^ 2 ≤ nsq (X - tw Q H) := by
      intro Q
      rw [nsq, Fintype.sum_prod_type]
      exact Finset.single_le_sum
        (f := fun a ↦ ∑ i, (X - tw Q H) (a, i) ^ 2)
        (fun a _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Finset.mem_univ p.1)
    refine le_trans (lintegral_mono fun Q ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      ((h0 hr (fun i ↦ X (p.1, i)) u hhr0 hu).trans (ENNReal.ofReal_le_ofReal ?_))
    · have := mul_le_mul_of_nonneg_left (hrow Q) (sq_nonneg u)
      nlinarith [Real.pi_pos]
    · have h3 : (1 + u * N) / (2 * c) ≤ u * ‖hr‖ := by
        rw [div_le_iff₀ (by positivity)]
        have h4 : u * N ≤ u * (c * ‖hr‖) := by gcongr; exact h2.le.trans (by gcongr)
        nlinarith
      have h5 : (u * ‖hr‖) ^ (-q) ≤ (2 * c) ^ q * (1 + u * N) ^ (-q) := by
        calc (u * ‖hr‖) ^ (-q) ≤ ((1 + u * N) / (2 * c)) ^ (-q) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)
          _ = _ := by
              rw [Real.div_rpow (by positivity) (by positivity),
                Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * c), div_inv_eq_mul, mul_comm]
      calc C₀ * (u * ‖hr‖) ^ (-q) ≤ C₀ * ((2 * c) ^ q * (1 + u * N) ^ (-q)) := by gcongr
        _ = C₀ * (2 * c) ^ q * (1 + u * N) ^ (-q) := by ring
        _ ≤ _ := by gcongr; linarith

/-- The ball bound passes to the vector of the entries. -/
private theorem growth_vec {ω : Measure (M → I ⊕ L → ℝ)} {e C : ℝ} (hg : Growth ω e C) :
    Growth (ω.map (vec 0)) e C := by
  intro y u hu hu1
  let A₀ : M → I ⊕ L → ℝ := fun a ↦ Sum.elim (fun i ↦ y (Sum.inl (a, i))) fun l ↦ y (Sum.inr (a, l))
  rw [Measure.map_apply (measurable_vec 0) measurableSet_closedBall]
  refine (measure_mono fun A hA ↦ ?_).trans (hg A₀ u hu hu1)
  rw [mem_preimage, mem_closedBall, dist_pi_le_iff hu.le] at hA
  refine (dist_pi_le_iff hu.le).2 fun a ↦ (dist_pi_le_iff hu.le).2 fun i ↦ ?_
  cases i with
  | inl i => exact hA (Sum.inl (a, i))
  | inr l =>
    have := hA (Sum.inr (a, l))
    simpa [vec, unc, shB, A₀] using this

private theorem continuous_join {J J' : Type*} :
    Continuous fun p : (J → ℝ) × (J' → ℝ) ↦ (Sum.elim p.1 p.2 : J ⊕ J' → ℝ) := by
  refine continuous_pi fun i ↦ ?_
  cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

/-- The double integral of a slice. -/
private noncomputable def dbl (ω : Measure (M → I ⊕ L → ℝ)) (u ε : ℝ) (Q : I → L → ℝ) : ℝ≥0∞ :=
  ∫⁻ A, ∫⁻ A', ENNReal.ofReal (Real.exp (-Real.pi * msq (fstC A - fstC A') / u ^ 2)) *
    ENNReal.ofReal (ε ^ (-(dm M * dm L)) *
      Real.exp (-Real.pi * msq (shB A Q - shB A' Q) / ε ^ 2)) ∂ω ∂ω

/-- The two scales. -/
private def scl (u ε : ℝ) : (M × I) ⊕ (M × L) → ℝ := Sum.elim (fun _ ↦ u) fun _ ↦ ε

private theorem scl_pos {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) (i : (M × I) ⊕ (M × L)) :
    0 < scl u ε i := by cases i <;> simpa [scl]

private theorem scl_prod {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) :
    ∏ i : (M × I) ⊕ (M × L), (scl u ε i)⁻¹ = u ^ (-(dm M * dm I)) * ε ^ (-(dm M * dm L)) := by
  have e1 : ∀ (y : ℝ) (n : ℕ), 0 < y → y ^ (-(dm M * (n : ℝ))) = (y⁻¹) ^ (Fintype.card M * n) :=
    fun y n hy ↦ by
      rw [Real.rpow_neg hy.le, dm, ← Nat.cast_mul, Real.rpow_natCast, inv_pow]
  rw [Fintype.prod_sum_type, dm, dm, dm, ← dm, e1 u _ hu, e1 ε _ hε]
  simp [scl]

private theorem scl_sum {u ε : ℝ} (Q : I → L → ℝ) (A A' : M → I ⊕ L → ℝ) :
    ∑ i, ((vec Q A i - vec Q A' i) / scl u ε i) ^ 2 =
      msq (fstC A - fstC A') / u ^ 2 + msq (shB A Q - shB A' Q) / ε ^ 2 := by
  rw [Fintype.sum_sum_type, msq_eq_nsq, msq_eq_nsq, nsq, nsq, Finset.sum_div, Finset.sum_div]
  simp only [vec, scl, Sum.elim_inl, Sum.elim_inr, div_pow, unc_sub, Pi.sub_apply]

private theorem dbl_eq (ω : Measure (M → I ⊕ L → ℝ)) [IsFiniteMeasure ω] {u ε : ℝ} (hu : 0 < u)
    (hε : 0 < ε) (Q : I → L → ℝ) : dbl ω u ε Q = ENNReal.ofReal (u ^ (dm M * dm I)) *
      ∫⁻ ξ, ‖ft (ω.map (vec Q)) ξ‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, (scl u ε i * ξ i) ^ 2)) := by
  have hm : Measurable fun p : ((M × I) ⊕ (M × L) → ℝ) × ((M × I) ⊕ (M × L) → ℝ) ↦
      ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, ((p.1 i - p.2 i) / scl u ε i) ^ 2)) := by fun_prop
  have hm1 : ∀ x : (M × I) ⊕ (M × L) → ℝ, Measurable fun y : (M × I) ⊕ (M × L) → ℝ ↦
      ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, ((x i - y i) / scl u ε i) ^ 2)) := fun x ↦ by
    fun_prop
  have hin : ∀ x : (M × I) ⊕ (M × L) → ℝ, ∫⁻ y, ENNReal.ofReal
      (Real.exp (-Real.pi * ∑ i, ((x i - y i) / scl u ε i) ^ 2)) ∂(ω.map (vec Q)) =
      ∫⁻ A', ENNReal.ofReal
        (Real.exp (-Real.pi * ∑ i, ((x i - vec Q A' i) / scl u ε i) ^ 2)) ∂ω := fun x ↦
    lintegral_map (hm1 x) (measurable_vec Q)
  have hm2 : Measurable fun x : (M × I) ⊕ (M × L) → ℝ ↦ ∫⁻ y, ENNReal.ofReal
      (Real.exp (-Real.pi * ∑ i, ((x i - y i) / scl u ε i) ^ 2)) ∂(ω.map (vec Q)) :=
    hm.lintegral_prod_right'
  rw [lintegral_ft_gauss _ _ (scl_pos hu hε), lintegral_map hm2 (measurable_vec Q), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, dbl]
  refine lintegral_congr fun A ↦ ?_
  rw [hin, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun A' ↦ ?_
  rw [scl_sum, scl_prod hu hε, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h5 : u ^ (dm M * dm I) * u ^ (-(dm M * dm I)) = 1 := by
    rw [← Real.rpow_add hu, add_neg_cancel, Real.rpow_zero]
  rw [mul_add, Real.exp_add, ← mul_assoc (u ^ (dm M * dm I)), h5, one_mul, mul_div_assoc,
    mul_div_assoc]
  ring

/-- The kernel of the frequency integral of a slice. -/
private noncomputable def kr (P : ((M × I) ⊕ (M × L) → ℝ) → ℝ≥0∞) (u : ℝ) (Q : I → L → ℝ)
    (X : M × I → ℝ) (H : M × L → ℝ) : ℝ≥0∞ :=
  P (Sum.elim X H) * ENNReal.ofReal (Real.exp (-Real.pi * (u ^ 2 * nsq (X - tw Q H))))

private theorem measurable_kr {P : ((M × I) ⊕ (M × L) → ℝ) → ℝ≥0∞} (hP : Measurable P) (u : ℝ) :
    Measurable fun p : (I → L → ℝ) × (M × I → ℝ) × (M × L → ℝ) ↦ kr P u p.1 p.2.1 p.2.2 := by
  have h5 : Continuous fun p : (I → L → ℝ) × (M × I → ℝ) × (M × L → ℝ) ↦
      Real.exp (-Real.pi * (u ^ 2 * nsq (p.2.1 - tw p.1 p.2.2))) := by
    unfold nsq tw
    simp only [Pi.sub_apply]
    fun_prop
  exact (hP.comp (continuous_join.measurable.comp measurable_snd)).mul h5.measurable.ennreal_ofReal

/-- A shear in the first block does not change the integral. -/
private theorem shear_le (F : ((M × I) ⊕ (M × L) → ℝ) → ℝ≥0∞) (hF : Measurable F)
    (G : (M × I → ℝ) → (M × L → ℝ) → ℝ≥0∞) (hG : Measurable (Function.uncurry G))
    (T : (M × L → ℝ) → M × I → ℝ) (hT : Measurable T)
    (h : ∀ X H, F (Sum.elim X H) ≤ G (X + T H) H) :
    ∫⁻ ξ, F ξ ≤ ∫⁻ X : M × I → ℝ, ∫⁻ H : M × L → ℝ, G X H := by
  have hG' : Measurable (Function.uncurry fun X H ↦ G (X + T H) H) :=
    hG.comp ((measurable_fst.add (hT.comp measurable_snd)).prodMk measurable_snd)
  rw [lintegral_sumType F hF]
  calc _ ≤ ∫⁻ X : M × I → ℝ, ∫⁻ H : M × L → ℝ, G (X + T H) H :=
        lintegral_mono fun X ↦ lintegral_mono fun H ↦ h X H
    _ = ∫⁻ H : M × L → ℝ, ∫⁻ X : M × I → ℝ, G (X + T H) H :=
        lintegral_lintegral_swap hG'.aemeasurable
    _ = ∫⁻ H : M × L → ℝ, ∫⁻ X : M × I → ℝ, G X H :=
        lintegral_congr fun H ↦ lintegral_add_right_eq_self (fun X ↦ G X H) (T H)
    _ = ∫⁻ X : M × I → ℝ, ∫⁻ H : M × L → ℝ, G X H :=
        (lintegral_lintegral_swap hG.aemeasurable).symm

private theorem measurable_kr1 {P : ((M × I) ⊕ (M × L) → ℝ) → ℝ≥0∞} (hP : Measurable P) (u : ℝ)
    (Q : I → L → ℝ) : Measurable (Function.uncurry (kr P u Q)) :=
  (measurable_kr hP u).comp (measurable_prodMk_left (x := Q))

private theorem exp_drop (u ε : ℝ) (X : M × I → ℝ) (H : M × L → ℝ) :
    Real.exp (-Real.pi * ∑ i, (scl u ε i * (Sum.elim X H : (M × I) ⊕ (M × L) → ℝ) i) ^ 2) ≤
      Real.exp (-Real.pi * (u ^ 2 * nsq X)) := by
  refine Real.exp_le_exp.2 ?_
  rw [Fintype.sum_sum_type]
  simp only [scl, Sum.elim_inl, Sum.elim_inr, mul_pow, ← Finset.mul_sum]
  have h7 : 0 ≤ ε ^ 2 * ∑ i, H i ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [nsq]
  nlinarith [Real.pi_pos]

private theorem slice_pt (P : ((M × I) ⊕ (M × L) → ℝ) → ℝ≥0∞) (u ε : ℝ) (Q : I → L → ℝ)
    (X : M × I → ℝ) (H : M × L → ℝ) : P (Sum.elim (X + tw Q H) H) *
      ENNReal.ofReal (Real.exp
        (-Real.pi * ∑ i, (scl u ε i * (Sum.elim X H : (M × I) ⊕ (M × L) → ℝ) i) ^ 2)) ≤
      kr P u Q (X + tw Q H) H := by
  unfold kr
  rw [add_sub_cancel_right]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (exp_drop u ε X H)) _

private theorem slice_shear (P F : ((M × I) ⊕ (M × L) → ℝ) → ℝ≥0∞) (hP : Measurable P)
    (hF : Measurable F) (u ε : ℝ) (Q : I → L → ℝ)
    (h : ∀ X H, F (Sum.elim X H) = P (Sum.elim (X + tw Q H) H)) :
    ∫⁻ ξ, F ξ * ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, (scl u ε i * ξ i) ^ 2)) ≤
      ∫⁻ X : M × I → ℝ, ∫⁻ H : M × L → ℝ, kr P u Q X H := by
  have hm2 : Measurable fun ξ : (M × I) ⊕ (M × L) → ℝ ↦
      F ξ * ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, (scl u ε i * ξ i) ^ 2)) :=
    hF.mul (by fun_prop)
  have htw : Measurable fun H : M × L → ℝ ↦ (tw Q H : M × I → ℝ) := by
    have : Continuous fun H : M × L → ℝ ↦ (tw Q H : M × I → ℝ) := by unfold tw; fun_prop
    exact this.measurable
  refine shear_le _ hm2 _ (measurable_kr1 hP u Q) (tw Q) htw fun X H ↦ ?_
  rw [h]
  exact slice_pt P u ε Q X H

private theorem one_slice (ω : Measure (M → I ⊕ L → ℝ)) [IsFiniteMeasure ω] {u ε : ℝ} (hu : 0 < u)
    (hε : 0 < ε) (Q : I → L → ℝ) : dbl ω u ε Q ≤ ENNReal.ofReal (u ^ (dm M * dm I)) *
      ∫⁻ X : M × I → ℝ, ∫⁻ H : M × L → ℝ,
        kr (fun ζ ↦ ‖ft (ω.map (vec 0)) ζ‖ₑ ^ 2) u Q X H := by
  rw [dbl_eq ω hu hε Q]
  exact mul_le_mul_right (slice_shear _ _ ((continuous_ft _).measurable.enorm.pow_const 2)
    ((continuous_ft _).measurable.enorm.pow_const 2) u ε Q
    fun X H ↦ by rw [ft_vec ω Q X H]) _

/-- The integral over the slices. -/
private theorem slice_avg {C₂ : ℝ} (hC₂ : 0 < C₂)
    (h2 : ∀ (X : M × I → ℝ) (H : M × L → ℝ) (u : ℝ), 0 < u →
      ∫⁻ Q in closedBall (0 : I → L → ℝ) 1,
        ENNReal.ofReal (Real.exp (-Real.pi * (u ^ 2 * nsq (X - tw Q H)))) ≤
        ENNReal.ofReal (C₂ * (1 + u * ‖(Sum.elim X H : (M × I) ⊕ (M × L) → ℝ)‖) ^ (-dm I)))
    {P : ((M × I) ⊕ (M × L) → ℝ) → ℝ≥0∞} (hP : Measurable P) (hPt : ∀ ζ, P ζ ≠ ∞) {u : ℝ}
    (hu : 0 < u) : ∫⁻ Q in closedBall (0 : I → L → ℝ) 1, (∫⁻ X : M × I → ℝ, ∫⁻ H : M × L → ℝ,
      kr P u Q X H) ≤
      ENNReal.ofReal C₂ * ∫⁻ ζ, P ζ * ENNReal.ofReal ((1 + u * ‖ζ‖) ^ (-dm I)) := by
  let W : ((M × I) ⊕ (M × L) → ℝ) → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal C₂ *
    (P ζ * ENNReal.ofReal ((1 + u * ‖ζ‖) ^ (-dm I)))
  have hW : Measurable W := by
    have : Measurable fun ζ : (M × I) ⊕ (M × L) → ℝ ↦ (1 + u * ‖ζ‖) ^ (-dm I) := by fun_prop
    exact (hP.mul this.ennreal_ofReal).const_mul _
  have hWj : Measurable (Function.uncurry fun (X : M × I → ℝ) (H : M × L → ℝ) ↦ W (Sum.elim X H)) :=
    hW.comp continuous_join.measurable
  rw [lintegral_swap3 _ volume volume (fun Q X H ↦ kr P u Q X H) (measurable_kr hP u),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change _ ≤ ∫⁻ ζ, W ζ
  rw [lintegral_sumType _ hW, lintegral_lintegral_swap hWj.aemeasurable]
  refine lintegral_mono fun H ↦ lintegral_mono fun X ↦ ?_
  simp only [kr, W]
  rw [lintegral_const_mul' _ _ (hPt _)]
  refine (mul_le_mul_right (h2 X H u hu) _).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hC₂.le]; ring

/-- The sum over the scales. -/
private theorem scale_sum (b C C₀ s θ q : ℝ) (hC : 0 ≤ C) (hC₀ : 0 < C₀) (hs0 : 0 ≤ s) (hθ : θ < q)
    (hn : dm ι = s + θ) : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ ν : Measure (ι → ℝ), IsFiniteMeasure ν →
      ν (closedBall 0 b)ᶜ = 0 → Growth ν s C → ν univ ≤ ENNReal.ofReal C₀ → ∀ u : ℝ, 0 < u → u ≤ 1 →
        ∫⁻ ζ, ‖ft ν ζ‖ₑ ^ 2 * ENNReal.ofReal ((1 + u * ‖ζ‖) ^ (-q)) ≤
          ENNReal.ofReal (C₁ * u ^ (-θ)) := by
  obtain ⟨C₃, hC₃, h3⟩ := weight_le_gauss (ι := ι) (-q)
  obtain ⟨C₄, hC₄, h4⟩ := ball_energy (ι := ι) b s C hC hs0
  set r : ℝ := (2 : ℝ) ^ (θ - q) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hrr : 0 < (1 - r)⁻¹ := inv_pos.2 (by linarith)
  refine ⟨C₃ * (C₄ * C₀) * (1 - r)⁻¹, by positivity, fun ν hνf hνb hνg hνm u hu hu1 ↦ ?_⟩
  have hP : Measurable fun ζ ↦ ‖ft ν ζ‖ₑ ^ 2 := (continuous_ft ν).measurable.enorm.pow_const 2
  have hterm : ∀ i : ℕ, ∫⁻ ζ, ‖ft ν ζ‖ₑ ^ 2 * ENNReal.ofReal
      (Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ i * u * ζ j) ^ 2)) ≤
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ i * u) ^ (-θ) * (C₄ * C₀)) := by
    intro i
    set w : ℝ := (2 : ℝ)⁻¹ ^ i * u with hw
    have hw0 : 0 < w := by positivity
    have hw1 : w ≤ 1 := mul_le_one₀ (pow_le_one₀ (by norm_num) (by norm_num)) hu.le hu1
    rw [lintegral_ft_gauss ν (fun _ ↦ w) fun _ ↦ hw0]
    calc _ ≤ ENNReal.ofReal (∏ _j : ι, w⁻¹) * ∫⁻ _, ENNReal.ofReal (C₄ * w ^ s) ∂ν :=
          mul_le_mul_right (lintegral_mono fun x ↦ h4 ν hνf hνb hνg w hw0 hw1 x) _
      _ ≤ ENNReal.ofReal (∏ _j : ι, w⁻¹) *
          (ENNReal.ofReal (C₄ * w ^ s) * ENNReal.ofReal C₀) := by
          rw [lintegral_const]
          exact mul_le_mul_right (mul_le_mul_right hνm _) _
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h5 : ∏ _j : ι, w⁻¹ = w ^ (-(s + θ)) := by
            rw [Finset.prod_const, Finset.card_univ, ← hn, Real.rpow_neg hw0.le, Real.rpow_natCast,
              inv_pow]
          have h6 : w ^ (-(s + θ)) * w ^ s = w ^ (-θ) := by
            rw [← Real.rpow_add hw0]; congr 1; ring
          rw [h5, ← h6]; ring
  have hm : ∀ i : ℕ, Measurable fun ζ : ι → ℝ ↦ ‖ft ν ζ‖ₑ ^ 2 * ENNReal.ofReal
      (Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ i * u * ζ j) ^ 2)) := fun i ↦ hP.mul (by fun_prop)
  calc _ ≤ ∫⁻ ζ, ∑' i : ℕ, ENNReal.ofReal (C₃ * ((2 : ℝ) ^ (-q)) ^ i) * (‖ft ν ζ‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ i * u * ζ j) ^ 2))) := by
        refine lintegral_mono fun ζ ↦ (mul_le_mul_right (h3 u ζ hu) _).trans (le_of_eq ?_)
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun i ↦ by ring
    _ = ∑' i : ℕ, ENNReal.ofReal (C₃ * ((2 : ℝ) ^ (-q)) ^ i) * ∫⁻ ζ, ‖ft ν ζ‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ i * u * ζ j) ^ 2)) := by
        rw [lintegral_tsum fun i ↦ ((hm i).const_mul _).aemeasurable]
        exact tsum_congr fun i ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ∑' i : ℕ, ENNReal.ofReal (C₃ * (C₄ * C₀) * u ^ (-θ) * r ^ i) := by
        refine ENNReal.tsum_le_tsum fun i ↦ (mul_le_mul_right (hterm i) _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h5 : ((2 : ℝ)⁻¹ ^ i * u) ^ (-θ) = ((2 : ℝ) ^ θ) ^ i * u ^ (-θ) := by
          rw [Real.mul_rpow (by positivity) hu.le, ← Real.rpow_pow_comm (by norm_num),
            Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv]
        have h6 : r ^ i = ((2 : ℝ) ^ θ) ^ i * ((2 : ℝ) ^ (-q)) ^ i := by
          rw [hr, sub_eq_add_neg, Real.rpow_add two_pos, mul_pow]
        rw [h5, h6]; ring
    _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity)
          ((summable_geometric_of_lt_one hr0.le hr1).mul_left _), tsum_mul_left,
          tsum_geometric_of_lt_one hr0.le hr1]
        congr 1; ring

/-- Without rows everything is bounded by the masses. -/
private theorem slice_empty [IsEmpty M] (θ C₀ : ℝ) (hC₀ : 0 < C₀) (h0 : 0 ≤ θ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ ω : Measure (M → I ⊕ L → ℝ), ω univ ≤ ENNReal.ofReal C₀ →
      ∀ u ε : ℝ, 0 < u → u ≤ 1 → 0 < ε →
        ∫⁻ Q in closedBall (0 : I → L → ℝ) 1, dbl ω u ε Q ≤
          ENNReal.ofReal (C₁ * u ^ (dm M * dm I - θ)) := by
  set V : ℝ := (volume (closedBall (0 : I → L → ℝ) 1)).toReal with hV
  have hVe : volume (closedBall (0 : I → L → ℝ) 1) = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal (isCompact_closedBall _ _).measure_lt_top.ne).symm
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hm0 : dm M = 0 := by simp [dm]
  refine ⟨V * (C₀ * C₀) + 1, by positivity, fun ω hmass u ε hu hu1 hε ↦ ?_⟩
  have h1 : ∀ X : M → I → ℝ, msq X = 0 := fun X ↦ by simp [msq]
  have h2 : ∀ X : M → L → ℝ, msq X = 0 := fun X ↦ by simp [msq]
  have hin : ∀ Q : I → L → ℝ, dbl ω u ε Q ≤ ENNReal.ofReal (C₀ * C₀) := by
    intro Q
    have h3 : dbl ω u ε Q = ω univ * ω univ := by
      simp only [dbl, h1, h2, hm0, zero_mul, neg_zero, Real.rpow_zero, mul_zero, zero_div,
        Real.exp_zero, mul_one, ENNReal.ofReal_one, lintegral_const, one_mul]
    rw [h3, ENNReal.ofReal_mul hC₀.le]
    exact mul_le_mul' hmass hmass
  calc _ ≤ ∫⁻ _ in closedBall (0 : I → L → ℝ) 1, ENNReal.ofReal (C₀ * C₀) := lintegral_mono hin
    _ = ENNReal.ofReal (V * (C₀ * C₀)) := by
        rw [setLIntegral_const, hVe, ← ENNReal.ofReal_mul (by positivity), mul_comm]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 1 ≤ u ^ (dm M * dm I - θ) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu hu1 (by rw [hm0]; linarith)
        calc V * (C₀ * C₀) ≤ (V * (C₀ * C₀) + 1) * 1 := by linarith
          _ ≤ _ := by gcongr

private theorem vec_ball {b : ℝ} (hb : 0 < b) {ω : Measure (M → I ⊕ L → ℝ)}
    (hbox : ω (closedBall 0 b)ᶜ = 0) : (ω.map (vec 0)) (closedBall 0 b)ᶜ = 0 := by
  rw [Measure.map_apply (measurable_vec 0) measurableSet_closedBall.compl]
  have hsub : vec 0 ⁻¹' (closedBall 0 b)ᶜ ⊆ (closedBall (0 : M → I ⊕ L → ℝ) b)ᶜ := by
    rw [preimage_compl]
    refine compl_subset_compl.2 fun A hA2 ↦ ?_
    rw [mem_preimage, mem_closedBall_zero_iff]
    rw [mem_closedBall_zero_iff] at hA2
    refine (pi_norm_le_iff_of_nonneg hb.le).2 fun p ↦ ?_
    cases p with
    | inl p => exact ((norm_le_pi_norm (A p.1) _).trans (norm_le_pi_norm A p.1)).trans hA2
    | inr p =>
      have := ((norm_le_pi_norm (A p.1) (Sum.inr p.2)).trans (norm_le_pi_norm A p.1)).trans hA2
      simpa [vec, unc, shB] using this
  exact measure_mono_null hsub hbox

theorem slice_energy (b C θ : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (h0 : 0 ≤ θ) (h2 : θ < dm I) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ ω : Measure (M → I ⊕ L → ℝ), IsFiniteMeasure ω →
      ω (closedBall 0 b)ᶜ = 0 → Growth ω (dm M * dm (I ⊕ L) - θ) C →
      ∀ u ε : ℝ, 0 < u → u ≤ 1 → 0 < ε →
        ∫⁻ Q in closedBall (0 : I → L → ℝ) 1, (∫⁻ A, ∫⁻ A',
          ENNReal.ofReal (Real.exp (-Real.pi * msq (fstC A - fstC A') / u ^ 2)) *
            ENNReal.ofReal (ε ^ (-(dm M * dm L)) *
              Real.exp (-Real.pi * msq (shB A Q - shB A' Q) / ε ^ 2)) ∂ω ∂ω) ≤
          ENNReal.ofReal (C₁ * u ^ (dm M * dm I - θ)) := by
  obtain ⟨C₀, hC₀, hmass⟩ := mass_le_compact (isCompact_closedBall (0 : M → I ⊕ L → ℝ) b)
    (dm M * dm (I ⊕ L) - θ) C
  rcases isEmpty_or_nonempty M with hM | hM
  · obtain ⟨C₁, hC₁, h1⟩ := slice_empty (M := M) (I := I) (L := L) θ C₀ hC₀ h0
    exact ⟨C₁, hC₁, fun ω _ hbox hg u ε hu hu1 hε ↦ h1 ω (hmass ω hbox hg) u ε hu hu1 hε⟩
  have hM1 : 1 ≤ dm M := by
    have : 1 ≤ Fintype.card M := Fintype.card_pos
    exact_mod_cast this
  have hq0 : 0 < dm I := h0.trans_lt h2
  have hIL : dm (I ⊕ L) = dm I + dm L := by simp [dm]
  have hL0 : 0 ≤ dm L := Nat.cast_nonneg _
  have hs0 : 0 ≤ dm M * dm (I ⊕ L) - θ := by rw [hIL]; nlinarith
  have hn : dm ((M × I) ⊕ (M × L)) = (dm M * dm (I ⊕ L) - θ) + θ := by
    simp only [dm, Fintype.card_sum, Fintype.card_prod]; push_cast; ring
  obtain ⟨C₂, hC₂, h2'⟩ := slice_weight (M := M) (I := I) (L := L)
  obtain ⟨C₃, hC₃, h3⟩ := scale_sum (ι := (M × I) ⊕ (M × L)) b C C₀ _ θ (dm I) hC hC₀ hs0 h2 hn
  refine ⟨C₂ * C₃, by positivity, fun ω hω hbox hg u ε hu hu1 hε ↦ ?_⟩
  have hνm : (ω.map (vec 0)) univ ≤ ENNReal.ofReal C₀ := by
    rw [Measure.map_apply (measurable_vec 0) MeasurableSet.univ, preimage_univ]
    exact hmass ω hbox hg
  have hsum := h3 (ω.map (vec 0)) inferInstance (vec_ball hb hbox) (growth_vec hg) hνm u hu hu1
  have hP : Measurable fun ζ ↦ ‖ft (ω.map (vec 0)) ζ‖ₑ ^ 2 :=
    (continuous_ft _).measurable.enorm.pow_const 2
  have hQ := slice_avg hC₂ h2' hP (fun ζ ↦ ENNReal.pow_ne_top enorm_ne_top) hu
  change ∫⁻ Q in closedBall (0 : I → L → ℝ) 1, dbl ω u ε Q ≤ _
  refine (lintegral_mono fun Q ↦ one_slice ω hu hε Q).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (hQ.trans (mul_le_mul_right hsum _)) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hC₂.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [sub_eq_add_neg, Real.rpow_add hu]
  ring

end NullSec
