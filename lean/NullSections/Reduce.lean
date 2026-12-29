-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.ReduceTools
public import NullSections.Borel

/-!
# Reduction to small codimension

Projection along a random subspace of the plane keeps the energy and the null sections.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

/-- The controlling sum is jointly measurable. -/
private theorem measurable_wsum {J : Type*} [Fintype J] (s : ℝ)
    (σ : Kernel (M → J ⊕ L → ℝ) ((J ⊕ L) ⊕ M → ℝ)) [IsFiniteKernel σ] :
    Measurable fun q : ((M → J ⊕ L → ℝ) × (J ⊕ M → L → ℝ)) × ((J ⊕ L) ⊕ M → ℝ) ↦
      wsum s q.1.2 (σ q.1.1) q.2 := by
  refine Measurable.tsum fun i ↦ Measurable.const_mul ?_ _
  have hT : Measurable fun r : (((M → J ⊕ L → ℝ) × (J ⊕ M → L → ℝ)) × ((J ⊕ L) ⊕ M → ℝ)) ×
      ((J ⊕ L) ⊕ M → ℝ) ↦ TD r.1.1.2 (r.1.2 - r.2) :=
    continuous_TD₂.measurable.comp ((measurable_snd.comp (measurable_fst.comp
      measurable_fst)).prodMk ((measurable_snd.comp measurable_fst).sub measurable_snd))
  have hS : MeasurableSet {r : (((M → J ⊕ L → ℝ) × (J ⊕ M → L → ℝ)) × ((J ⊕ L) ⊕ M → ℝ)) ×
      ((J ⊕ L) ⊕ M → ℝ) | ‖TD r.1.1.2 (r.1.2 - r.2)‖ ≤ (2 : ℝ)⁻¹ ^ i} :=
    measurableSet_le hT.norm measurable_const
  exact Kernel.measurable_kernel_prodMk_left (κ := σ.comap
    (fun q : ((M → J ⊕ L → ℝ) × (J ⊕ M → L → ℝ)) × ((J ⊕ L) ⊕ M → ℝ) ↦ q.1.1)
    (measurable_fst.comp measurable_fst)) hS

private theorem measurable_glue {J : Type*} [Fintype J] (D : J ⊕ M → L → ℝ) :
    Measurable fun X : M → J → ℝ ↦ glue X D :=
  (continuous_glue₂.comp (Continuous.prodMk_left D)).measurable

/-- The truncated projections form a kernel. -/
private theorem exists_trunc {J : Type*} [Fintype J] (s : ℝ) (D : J ⊕ M → L → ℝ)
    (σ : Kernel (M → J ⊕ L → ℝ) ((J ⊕ L) ⊕ M → ℝ)) [IsFiniteKernel σ] (N : ℕ) :
    ∃ τ : Kernel (M → J → ℝ) (J ⊕ M → ℝ), ∀ X, τ X =
      ((σ (glue X D)).restrict {x | wsum s D (σ (glue X D)) x ≤ N}).map (TD D) := by
  let S : Set ((M → J → ℝ) × ((J ⊕ L) ⊕ M → ℝ)) := {q | wsum s D (σ (glue q.1 D)) q.2 ≤ N}
  have hS : MeasurableSet S := by
    have h1 : Measurable fun q : (M → J → ℝ) × ((J ⊕ L) ⊕ M → ℝ) ↦
        wsum s D (σ (glue q.1 D)) q.2 := (measurable_wsum s σ).comp
      ((((measurable_glue D).comp measurable_fst).prodMk measurable_const).prodMk measurable_snd)
    exact measurableSet_le h1 measurable_const
  let w : (M → J → ℝ) → ((J ⊕ L) ⊕ M → ℝ) → ℝ≥0∞ := fun X x ↦ S.indicator (fun _ ↦ 1) (X, x)
  have hw : Measurable (Function.uncurry w) := measurable_const.indicator hS
  refine ⟨((σ.comap (fun X ↦ glue X D) (measurable_glue D)).withDensity w).map (TD D), fun X ↦ ?_⟩
  rw [Kernel.map_apply _ (continuous_TD D).measurable, Kernel.withDensity_apply _ hw,
    Kernel.comap_apply]
  have h2 : w X = ({x | wsum s D (σ (glue X D)) x ≤ N} : Set ((J ⊕ L) ⊕ M → ℝ)).indicator 1 := rfl
  have h3 : MeasurableSet {x | wsum s D (σ (glue X D)) x ≤ N} := measurable_prodMk_left hS
  rw [h2, withDensity_indicator_one h3]

/-- The average of the controlling sum is finite. -/
private theorem wsum_average {J : Type*} [Fintype J] (b s s₁ Cσ : ℝ) (hb : 0 < b) (hCσ : 0 ≤ Cσ)
    (hs0 : 0 < s) (hs : s < s₁) (hsJ : s < dm J) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ A ∈ closedBall (0 : M → J ⊕ L → ℝ) b, ∀ α : Measure ((J ⊕ L) ⊕ M → ℝ), α univ ≤ 1 →
        Growth α s₁ Cσ →
          ∫⁻ Q in closedBall (0 : J → L → ℝ) 1, ∫⁻ x, wsum s (toD A Q) α x ∂α ≤ C := by
  obtain ⟨s₂, hs2, hs3⟩ := exists_between (lt_min hs hsJ)
  obtain ⟨hs4, hs5⟩ := lt_min_iff.1 hs3
  obtain ⟨C₀, hC₀, h⟩ := proj_energy (J := J) (L := L) (M := M) b s₁ s₂ Cσ hb hCσ (hs0.trans hs2)
    hs5.le hs4
  set r : ℝ := (2 : ℝ) ^ (s - s₂) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hsum := (summable_geometric_of_lt_one hr0.le hr1).mul_left C₀
  refine ⟨ENNReal.ofReal (∑' i : ℕ, C₀ * r ^ i), ENNReal.ofReal_ne_top, fun A hA α hα hg ↦ ?_⟩
  have hαf : IsFiniteMeasure α := ⟨hα.trans_lt ENNReal.one_lt_top⟩
  have hm : ∀ i : ℕ, Measurable fun q : (J ⊕ M → L → ℝ) × ((J ⊕ L) ⊕ M → ℝ) ↦
      ENNReal.ofReal (((2 : ℝ) ^ i) ^ s) * α {z | ‖TD q.1 (q.2 - z)‖ ≤ (2 : ℝ)⁻¹ ^ i} :=
    fun i ↦ (measurable_near _ α).const_mul _
  have htD : Measurable fun Q : J → L → ℝ ↦ toD A Q :=
    (continuous_toD.comp (Continuous.prodMk_right A)).measurable
  have hm2 : ∀ i : ℕ, Measurable fun D : J ⊕ M → L → ℝ ↦ ∫⁻ x,
      ENNReal.ofReal (((2 : ℝ) ^ i) ^ s) * α {z | ‖TD D (x - z)‖ ≤ (2 : ℝ)⁻¹ ^ i} ∂α :=
    fun i ↦ Measurable.lintegral_prod_right' (hm i)
  have h1 : ∀ D : J ⊕ M → L → ℝ, ∫⁻ x, wsum s D α x ∂α = ∑' i : ℕ, ∫⁻ x,
      ENNReal.ofReal (((2 : ℝ) ^ i) ^ s) * α {z | ‖TD D (x - z)‖ ≤ (2 : ℝ)⁻¹ ^ i} ∂α := fun D ↦
    lintegral_tsum fun i ↦ ((hm i).comp measurable_prodMk_left).aemeasurable
  have hm3 : ∀ i : ℕ, Measurable fun Q : J → L → ℝ ↦ ∫⁻ x, ENNReal.ofReal (((2 : ℝ) ^ i) ^ s) *
      α {z | ‖TD (toD A Q) (x - z)‖ ≤ (2 : ℝ)⁻¹ ^ i} ∂α := fun i ↦ (hm2 i).comp htD
  simp only [h1]
  rw [lintegral_tsum fun i ↦ (hm3 i).aemeasurable,
    ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity) hsum]
  refine ENNReal.tsum_le_tsum fun i ↦ ?_
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (h A hA α hα hg _ (by positivity)) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have e1 : ((2 : ℝ)⁻¹ ^ i) ^ s₂ = (2 : ℝ) ^ (-(i * s₂)) := by
    rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_neg two_pos.le]
  have e2 : r ^ i = (2 : ℝ) ^ ((s - s₂) * i) := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  have e3 : ((2 : ℝ) ^ i) ^ s = (2 : ℝ) ^ (i * s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  have e4 : (2 : ℝ) ^ (i * s) * 2 ^ (-(i * s₂)) = 2 ^ ((s - s₂) * i) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  rw [e1, e2, e3]
  linear_combination C₀ * e4

/-- For almost every slice the controlling sum is finite almost everywhere. -/
private theorem wsum_finite {J : Type*} [Fintype J] (b s s₁ Cσ : ℝ) (hb : 0 < b) (hCσ : 0 ≤ Cσ)
    (hs0 : 0 < s) (hs : s < s₁) (hsJ : s < dm J) (ω : Measure (M → J ⊕ L → ℝ)) [IsFiniteMeasure ω]
    (hbox : ω (closedBall 0 b)ᶜ = 0) (σ : Kernel (M → J ⊕ L → ℝ) ((J ⊕ L) ⊕ M → ℝ))
    [IsFiniteKernel σ] (hσ1 : ∀ A, σ A univ ≤ 1) (hσs : ∀ A, Growth (σ A) s₁ Cσ)
    (ω' : Kernel (J ⊕ M → L → ℝ) (M → J → ℝ)) [IsFiniteKernel ω']
    (hup : ∀ f : (M → J ⊕ L → ℝ) × (J → L → ℝ) → ℝ≥0∞, Measurable f →
      ∫⁻ D, (∫⁻ X, f (glue X D, fun i ↦ D (Sum.inl i)) ∂(ω' D)) ≤
        ∫⁻ A, (∫⁻ Q in closedBall 0 1, f (A, Q)) ∂ω) :
    ∀ᵐ D, ∀ᵐ X ∂(ω' D), ∀ᵐ x ∂(σ (glue X D)), wsum s D (σ (glue X D)) x < ∞ := by
  obtain ⟨C, hC, h⟩ := wsum_average (L := L) (M := M) b s s₁ Cσ hb hCσ hs0 hs hsJ
  let F : (M → J ⊕ L → ℝ) × (J ⊕ M → L → ℝ) → ℝ≥0∞ := fun q ↦ ∫⁻ x, wsum s q.2 (σ q.1) x ∂(σ q.1)
  have hF : Measurable F := Measurable.lintegral_kernel_prod_right'
    (κ := σ.comap (Prod.fst : (M → J ⊕ L → ℝ) × (J ⊕ M → L → ℝ) → _) measurable_fst)
    (measurable_wsum s σ)
  have h1 := hup (fun q ↦ F (q.1, toD q.1 q.2))
    (hF.comp (measurable_fst.prodMk continuous_toD.measurable))
  simp only [toD_glue] at h1
  have h2 : ∫⁻ A, (∫⁻ Q in closedBall 0 1, F (A, toD A Q)) ∂ω < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ ↦ C) ?_) ?_
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hbox] with A hA
      exact h A (not_not.1 hA) (σ A) (hσ1 A) (hσs A)
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hC) (measure_lt_top _ _)
  have hm : Measurable fun q : (J ⊕ M → L → ℝ) × (M → J → ℝ) ↦ F (glue q.2 q.1, q.1) :=
    hF.comp ((continuous_glue₂.measurable.comp (measurable_snd.prodMk measurable_fst)).prodMk
      measurable_fst)
  filter_upwards [ae_lt_top (Measurable.lintegral_kernel_prod_right' hm) (h1.trans_lt h2).ne]
    with D hD
  filter_upwards [ae_lt_top (hm.comp measurable_prodMk_left) hD.ne] with X hX
  have hw : Measurable fun x ↦ wsum s D (σ (glue X D)) x :=
    (measurable_wsum s σ).comp (measurable_prodMk_left (x := (glue X D, D)))
  exact ae_lt_top hw hX.ne

private theorem eq_zero_of_ae_false {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (h : ∀ᵐ _ ∂μ, False) : μ = 0 :=
  ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 h)

theorem reduce {J : Type*} [Fintype J] (b C Cσ θ' θ s s₁ d : ℝ) (hb : 0 < b) (hC : 0 ≤ C)
    (hCσ : 0 ≤ Cσ) (h0 : 0 ≤ θ') (h1 : θ' < θ) (h2 : θ < dm J) (hs0 : 0 < s) (hs : s < s₁)
    (hsJ : s < dm J) (hd : 0 ≤ d) {K : Set ((J ⊕ L) ⊕ M → ℝ)} (hK : IsCompact K)
    (ω : Measure (M → J ⊕ L → ℝ)) [IsFiniteMeasure ω] (hbox : ω (closedBall 0 b)ᶜ = 0)
    (hgr : Growth ω (dm M * dm (J ⊕ L) - θ') C)
    (σ : Kernel (M → J ⊕ L → ℝ) ((J ⊕ L) ⊕ M → ℝ)) (hσ1 : ∀ A, σ A univ ≤ 1)
    (hσK : ∀ A, σ A Kᶜ = 0) (hσs : ∀ A, Growth (σ A) s₁ Cσ)
    (hnull : ∀ᵐ A ∂ω, ∀ᵐ x ∂σ A, x ∈ nullPts d K A)
    (hsmall : ∀ (C₁ C₂ : ℝ) (K' : Set (J ⊕ M → ℝ)) (ω' : Measure (M → J → ℝ))
      (σ' : Kernel (M → J → ℝ) (J ⊕ M → ℝ)), 0 ≤ C₁ → 0 ≤ C₂ → IsCompact K' →
      IsFiniteMeasure ω' → ω' (closedBall 0 b)ᶜ = 0 → Growth ω' (dm M * dm J - θ) C₁ →
      (∀ X, σ' X univ ≤ 1) → (∀ X, σ' X K'ᶜ = 0) → (∀ X, Growth (σ' X) s C₂) →
      (∀ᵐ X ∂ω', ∀ᵐ y ∂σ' X, y ∈ nullPts d K' X) → ∀ᵐ X ∂ω', σ' X = 0) :
    ∀ᵐ A ∂ω, σ A = 0 := by
  rcases hd.eq_or_lt with hd0 | hd'
  · filter_upwards [hnull] with A hA
    refine eq_zero_of_ae_false ?_
    filter_upwards [hA] with x hx
    obtain ⟨hxK, h0'⟩ := hx
    rw [← hd0] at h0'
    have h3 := measure_mono_null (show {x} ⊆ {z | z ∈ K ∧ PA A z = PA A x} from
      singleton_subset_iff.2 ⟨hxK, rfl⟩) h0'
    rw [Measure.hausdorffMeasure_zero_singleton] at h3
    exact one_ne_zero h3
  have hσf : IsFiniteKernel σ := ⟨⟨1, ENNReal.one_lt_top, hσ1⟩⟩
  obtain ⟨ωN, b', hNf, hNb, hNg, -, hNu, hNn, hNc⟩ :=
    slice_one (L := L) b C θ' θ hb hC h0 h1 h2 ω hbox hgr
  have hmain : ∀ᵐ A ∂ω, σ A univ = 0 := by
    refine hNc _ (σ.measurable_coe MeasurableSet.univ) fun N ↦ ?_
    have hE := wsum_finite b s s₁ Cσ hb hCσ hs0 hs hsJ ω hbox σ hσ1 hσs (ωN N) (hNu N)
    filter_upwards [hE, hNn _ hnull N] with D hD1 hD2
    have hT := (continuous_TD D).measurable
    have hK' : IsCompact (TD D '' K) := hK.image (continuous_TD D)
    have hall : ∀ N' : ℕ, ∀ᵐ X ∂(ωN N D),
        σ (glue X D) {x | wsum s D (σ (glue X D)) x ≤ N'} = 0 := by
      intro N'
      obtain ⟨τ, hτ⟩ := exists_trunc s D σ N'
      have hz := hsmall N (4 ^ s * (N' + 1)) (TD D '' K) (ωN N D) τ (Nat.cast_nonneg _)
        (by positivity) hK' inferInstance (hNb N D) (hNg N D) (fun X ↦ ?_) (fun X ↦ ?_)
        (fun X ↦ ?_) ?_
      · filter_upwards [hz] with X hX
        rw [hτ] at hX
        have h3 := congrArg (fun μ : Measure (J ⊕ M → ℝ) ↦ μ univ) hX
        simpa only [Measure.map_apply hT MeasurableSet.univ, preimage_univ,
          Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] using h3
      · rw [hτ, Measure.map_apply hT MeasurableSet.univ, preimage_univ,
          Measure.restrict_apply_univ]
        exact (measure_mono (subset_univ _)).trans (hσ1 _)
      · rw [hτ, Measure.map_apply hT hK'.isClosed.measurableSet.compl, preimage_compl]
        refine le_antisymm ((Measure.restrict_apply_le _ _).trans ?_) bot_le
        exact (measure_mono_null (compl_subset_compl.2 (subset_preimage_image _ _)) (hσK _)).le
      · rw [hτ]
        exact growth_trunc s hs0 D _ (hσ1 _) N'
      · filter_upwards [hD2] with X hX
        have hmeas : MeasurableSet {y : J ⊕ M → ℝ | y ∈ nullPts d (TD D '' K) X} :=
          measurable_prodMk_left (measurableSet_null d hd' hK')
        rw [hτ]
        refine (ae_map_iff hT.aemeasurable hmeas).2 (ae_restrict_of_ae ?_)
        filter_upwards [hX] with x hx
        exact null_proj hd hx
    filter_upwards [hD1, ae_all_iff.2 hall] with X hX1 hX2
    have h4 : ∀ᵐ x ∂(σ (glue X D)), ∀ N' : ℕ, ¬ wsum s D (σ (glue X D)) x ≤ N' :=
      ae_all_iff.2 fun N' ↦ measure_eq_zero_iff_ae_notMem.1 (hX2 N')
    have h5 : σ (glue X D) = 0 := by
      refine eq_zero_of_ae_false ?_
      filter_upwards [hX1, h4] with x hx1 hx2
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hx1.ne
      exact hx2 n hn.le
    rw [h5]; rfl
  filter_upwards [hmain] with A hA
  exact Measure.measure_univ_eq_zero.1 hA

end NullSec
