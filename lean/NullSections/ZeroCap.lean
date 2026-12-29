-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Flag
public import NullSections.Tools
public import NullSections.Gauss

/-!
# The truncated density vanishes at null sections

Closed sets and dominated convergence on the graph.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

/-- The vector `(0, e)`. -/
def inrv (e : M → ℝ) : I ⊕ M → ℝ := Sum.elim (fun _ ↦ 0) e

/-- The Gaussian average of `h` around the plane through `y` parallel to the graph of `X`. -/
noncomputable def plav (N : ℕ) (X : M → I → ℝ) (h : (I ⊕ M → ℝ) → ℝ≥0∞) (y : I ⊕ M → ℝ) : ℝ≥0∞ :=
  ∫⁻ w, h w * ENNReal.ofReal ((2 : ℝ) ^ (N * dm M) *
    Real.exp (-Real.pi * ((4 : ℝ) ^ N * nsq (PA X (y - w)))))

theorem plav_eq (N : ℕ) (X : M → I → ℝ) (h : (I ⊕ M → ℝ) → ℝ≥0∞) (hm : Measurable h)
    (y : I ⊕ M → ℝ) :
    plav N X h y = ∫⁻ v : I → ℝ, ∫⁻ e : M → ℝ,
      h (y + up X v + inrv ((2 : ℝ)⁻¹ ^ N • e)) *
        ENNReal.ofReal (Real.exp (-Real.pi * nsq e)) := by
  have hs : (0 : ℝ) < (2 : ℝ)⁻¹ ^ N := by positivity
  have hc : Continuous fun w : I ⊕ M → ℝ ↦ (2 : ℝ) ^ (N * dm M) *
      Real.exp (-Real.pi * ((4 : ℝ) ^ N * nsq (PA X (y - w)))) := by
    have h1 : Continuous fun w : I ⊕ M → ℝ ↦ PA X (y - w) :=
      (continuous_PA X).comp (continuous_const.sub continuous_id)
    unfold nsq; fun_prop
  unfold plav
  rw [lintegral_sumType (fun w ↦ h w * ENNReal.ofReal ((2 : ℝ) ^ (N * dm M) *
    Real.exp (-Real.pi * ((4 : ℝ) ^ N * nsq (PA X (y - w))))))
    (hm.mul (ENNReal.measurable_ofReal.comp hc.measurable))]
  rw [← lintegral_add_left_eq_self _ (fun i ↦ y (Sum.inl i))]
  refine lintegral_congr fun v ↦ ?_
  have haff := lintegral_affine (ι := M) (fun a ↦ y (Sum.inr a) + ∑ i, X a i * v i) hs fun b ↦
    h (Sum.elim ((fun i ↦ y (Sum.inl i)) + v) b) * ENNReal.ofReal ((2 : ℝ) ^ (N * dm M) *
      Real.exp (-Real.pi * ((4 : ℝ) ^ N * nsq
        (PA X (y - Sum.elim ((fun i ↦ y (Sum.inl i)) + v) b)))))
  have hpow : ((((2 : ℝ)⁻¹ ^ N) ^ Fintype.card M)⁻¹) = (2 : ℝ) ^ (N * dm M) := by
    rw [← inv_pow, ← inv_pow, inv_inv, ← pow_mul, ← Real.rpow_natCast]
    congr 1; push_cast; rfl
  rw [hpow] at haff
  have hp0 : (0 : ℝ) < (2 : ℝ) ^ (N * dm M) := by positivity
  have hne : ENNReal.ofReal ((2 : ℝ) ^ (N * dm M)) ≠ 0 := by simpa using hp0
  refine (ENNReal.mul_right_inj hne ENNReal.ofReal_ne_top).1 ?_
  rw [← haff, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun e ↦ ?_
  have h1 : (Sum.elim ((fun i ↦ y (Sum.inl i)) + v)
      ((fun a ↦ y (Sum.inr a) + ∑ i, X a i * v i) + (2 : ℝ)⁻¹ ^ N • e) : I ⊕ M → ℝ) =
      y + up X v + inrv ((2 : ℝ)⁻¹ ^ N • e) := by
    funext i
    cases i <;> simp [up, inrv]
  rw [h1]
  have h2 : PA X (y - (y + up X v + inrv ((2 : ℝ)⁻¹ ^ N • e))) = -((2 : ℝ)⁻¹ ^ N • e) := by
    funext a
    simp only [PA, up, inrv, Pi.sub_apply, Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      add_zero, sub_add_cancel_left, mul_neg, Finset.sum_neg_distrib]
    ring
  have h3 : (4 : ℝ) ^ N * nsq (-((2 : ℝ)⁻¹ ^ N • e)) = nsq e := by
    simp only [nsq, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_sq, mul_pow, ← Finset.mul_sum]
    rw [← mul_assoc, ← pow_mul, mul_comm N 2, pow_mul, ← mul_pow]
    norm_num
  rw [h2, h3, ENNReal.ofReal_mul hp0.le]
  ring

theorem lintegral_gauss_one : ∫⁻ e : M → ℝ, ENNReal.ofReal (Real.exp (-Real.pi * nsq e)) = 1 := by
  have hint := integrable_gauss (fun _ : M ↦ (1 : ℝ)) fun _ ↦ one_pos
  have h1 : ∀ e : M → ℝ, Real.exp (-Real.pi * ∑ i, (1 * e i) ^ 2) = Real.exp (-Real.pi * nsq e) :=
    fun e ↦ by simp only [one_mul, nsq]
  simp only [h1] at hint
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun e ↦ (Real.exp_pos _).le)]
  have h2 : ∀ e : M → ℝ, Real.exp (-Real.pi * nsq e) = ∏ a, Real.exp (-Real.pi * e a ^ 2) :=
    fun e ↦ by rw [← Real.exp_sum, nsq, Finset.mul_sum]
  simp only [h2]
  rw [integral_fintype_prod_volume_eq_prod fun (_ : M) (x : ℝ) ↦ Real.exp (-Real.pi * x ^ 2)]
  have h3 : ∫ x : ℝ, Real.exp (-Real.pi * x ^ 2) = 1 := by
    rw [integral_gaussian, div_self Real.pi_ne_zero, Real.sqrt_one]
  simp only [h3, Finset.prod_const_one, ENNReal.ofReal_one]

theorem plav_le (R : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (X : M → I → ℝ) (h : (I ⊕ M → ℝ) → ℝ≥0∞)
    (y : I ⊕ M → ℝ) (Λ : ℝ≥0), Measurable h → (∀ w, h w ≤ Λ) → (∀ w, w ∉ closedBall 0 R → h w = 0) →
      plav N X h y ≤ Λ * ENNReal.ofReal C := by
  refine ⟨(volume (closedBall (0 : I → ℝ) R)).toReal + 1, by positivity,
    fun N X h y Λ hm hΛ hR ↦ ?_⟩
  rw [plav_eq N X h hm]
  have hbd : ∀ (v : I → ℝ), ∫⁻ e : M → ℝ, h (y + up X v + inrv ((2 : ℝ)⁻¹ ^ N • e)) *
      ENNReal.ofReal (Real.exp (-Real.pi * nsq e)) ≤
        (closedBall (-fun i ↦ y (Sum.inl i)) R).indicator (fun _ ↦ (Λ : ℝ≥0∞)) v := by
    intro v
    by_cases hv : v ∈ closedBall (-fun i ↦ y (Sum.inl i)) R
    · rw [indicator_of_mem hv]
      calc _ ≤ ∫⁻ e : M → ℝ, (Λ : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-Real.pi * nsq e)) :=
            lintegral_mono fun e ↦ by gcongr; exact hΛ _
        _ = Λ := by
            rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_gauss_one, mul_one]
    · rw [indicator_of_notMem hv, nonpos_iff_eq_zero, lintegral_eq_zero_iff' ?_]
      · refine ae_of_all _ fun e ↦ ?_
        change h _ * _ = 0
        rw [hR _ fun hw ↦ ?_, zero_mul]
        refine hv ?_
        rw [mem_closedBall_zero_iff] at hw
        rw [mem_closedBall, dist_eq_norm]
        refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hw)).2 fun i ↦ ?_
        refine le_trans (le_of_eq ?_) ((norm_le_pi_norm _ (Sum.inl i)).trans hw)
        simp [up, inrv, add_comm]
      · have hc : Continuous fun e : M → ℝ ↦ y + up X v + inrv ((2 : ℝ)⁻¹ ^ N • e) := by
          refine continuous_pi fun i ↦ ?_
          cases i <;> simp only [Pi.add_apply, inrv, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
        have hg : Continuous fun e : M → ℝ ↦ Real.exp (-Real.pi * nsq e) := by
          unfold nsq; fun_prop
        exact ((hm.comp hc.measurable).mul (ENNReal.measurable_ofReal.comp hg.measurable)).aemeasurable
  refine (lintegral_mono hbd).trans ?_
  rw [lintegral_indicator isClosed_closedBall.measurableSet, setLIntegral_const]
  gcongr
  have h1 : volume (closedBall (-fun i ↦ y (Sum.inl i)) R) = volume (closedBall (0 : I → ℝ) R) := by
    have h := measure_preimage_add (volume : Measure (I → ℝ)) (fun i ↦ y (Sum.inl i))
      (closedBall (0 : I → ℝ) R)
    rw [← h, preimage_add_closedBall, zero_sub]
  rw [h1, ← ENNReal.ofReal_toReal (isCompact_closedBall (0 : I → ℝ) R).measure_lt_top.ne]
  exact ENNReal.ofReal_le_ofReal (by simp)

theorem plav_tendsto {K : Set ((I ⊕ L) ⊕ M → ℝ)} (hK : IsCompact K) (X : M → I → ℝ)
    (D : I ⊕ M → L → ℝ) {x : (I ⊕ L) ⊕ M → ℝ} (hx : x ∈ nullPts (dm I) K (glue X D))
    (h : (I ⊕ M → ℝ) → ℝ≥0∞) (hm : Measurable h) (Λ : ℝ≥0) (hΛ : ∀ w, h w ≤ Λ)
    (hK0 : ∀ w, w ∉ TD D '' K → h w = 0) :
    Tendsto (fun N : ℕ ↦ plav N X h (TD D x)) atTop (𝓝 0) := by
  have hcomp : IsCompact (TD D '' K) := hK.image (continuous_TD D)
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
  set y := TD D x with hy
  have hsum : Continuous fun p : (I → ℝ) × (M → ℝ) × ℝ ↦
      (y + up X p.1 + inrv (p.2.2 • p.2.1) : I ⊕ M → ℝ) := by
    refine continuous_pi fun i ↦ ?_
    cases i <;> simp only [Pi.add_apply, up, inrv, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have hg : Continuous fun e : M → ℝ ↦ Real.exp (-Real.pi * nsq e) := by unfold nsq; fun_prop
  let F : ℕ → (I → ℝ) × (M → ℝ) → ℝ≥0∞ := fun N p ↦
    h (y + up X p.1 + inrv ((2 : ℝ)⁻¹ ^ N • p.2)) *
      ENNReal.ofReal (Real.exp (-Real.pi * nsq p.2))
  have hFm : ∀ N, Measurable (F N) := fun N ↦
    (hm.comp (hsum.comp (continuous_fst.prodMk (continuous_snd.prodMk
      continuous_const))).measurable).mul (ENNReal.measurable_ofReal.comp
        (hg.comp continuous_snd).measurable)
  let G : (I → ℝ) × (M → ℝ) → ℝ≥0∞ := fun p ↦
    (closedBall (-fun i ↦ y (Sum.inl i)) R).indicator (fun _ ↦ (Λ : ℝ≥0∞)) p.1 *
      ENNReal.ofReal (Real.exp (-Real.pi * nsq p.2))
  have hFG : ∀ N p, F N p ≤ G p := by
    intro N p
    refine mul_le_mul_left ?_ _
    by_cases hv : p.1 ∈ closedBall (-fun i ↦ y (Sum.inl i)) R
    · rw [indicator_of_mem hv]; exact hΛ _
    · rw [indicator_of_notMem hv, nonpos_iff_eq_zero]
      refine hK0 _ fun hw ↦ hv ?_
      have hw' := mem_closedBall_zero_iff.1 (hR hw)
      rw [mem_closedBall, dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hw')).2 fun i ↦ ?_
      refine le_trans (le_of_eq ?_) ((norm_le_pi_norm _ (Sum.inl i)).trans hw')
      simp [up, inrv, add_comm]
  have hGint : ∫⁻ p, G p ∂((volume : Measure (I → ℝ)).prod (volume : Measure (M → ℝ))) ≠ ∞ := by
    change ∫⁻ p : (I → ℝ) × (M → ℝ), (closedBall (-fun i ↦ y (Sum.inl i)) R).indicator
      (fun _ ↦ (Λ : ℝ≥0∞)) p.1 * ENNReal.ofReal (Real.exp (-Real.pi * nsq p.2)) ∂_ ≠ ∞
    rw [lintegral_prod_mul (g := fun e : M → ℝ ↦ ENNReal.ofReal (Real.exp (-Real.pi * nsq e)))
      (measurable_const.indicator
      isClosed_closedBall.measurableSet).aemeasurable
      (ENNReal.measurable_ofReal.comp hg.measurable).aemeasurable, lintegral_gauss_one, mul_one,
      lintegral_indicator isClosed_closedBall.measurableSet, setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (isCompact_closedBall _ _).measure_lt_top.ne
  have hlim : ∀ᵐ p ∂((volume : Measure (I → ℝ)).prod (volume : Measure (M → ℝ))),
      Tendsto (fun N ↦ F N p) atTop (𝓝 0) := by
    have hnull : ∀ᵐ v : I → ℝ, y + up X v ∉ TD D '' K :=
      measure_eq_zero_iff_ae_notMem.1 (flag_null hx)
    have hnull' : ∀ᵐ p ∂((volume : Measure (I → ℝ)).prod (volume : Measure (M → ℝ))),
        y + up X p.1 ∉ TD D '' K := Measure.quasiMeasurePreserving_fst.ae hnull
    filter_upwards [hnull'] with p hp
    have h1 : Tendsto (fun N : ℕ ↦ (y + up X p.1 + inrv ((2 : ℝ)⁻¹ ^ N • p.2) : I ⊕ M → ℝ))
        atTop (𝓝 (y + up X p.1 + inrv ((0 : ℝ) • p.2))) := by
      have h2 : Continuous fun s : ℝ ↦ (y + up X p.1 + inrv (s • p.2) : I ⊕ M → ℝ) :=
        hsum.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      exact (h2.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have h3 : (y + up X p.1 + inrv ((0 : ℝ) • p.2) : I ⊕ M → ℝ) = y + up X p.1 := by
      funext i; cases i <;> simp [inrv]
    rw [h3] at h1
    have h4 := h1.eventually (hcomp.isClosed.isOpen_compl.mem_nhds hp)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h4] with N hN
    change 0 = h _ * _
    rw [hK0 _ hN, zero_mul]
  have hdom := tendsto_lintegral_of_dominated_convergence G hFm (fun N ↦ ae_of_all _ (hFG N))
    hGint hlim
  rw [lintegral_zero] at hdom
  refine hdom.congr fun N ↦ ?_
  rw [plav_eq N X h hm, lintegral_prod _ (hFm N).aemeasurable]

end NullSec
