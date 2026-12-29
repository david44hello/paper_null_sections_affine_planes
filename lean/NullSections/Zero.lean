-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.SliceGood
public import NullSections.Cap
public import NullSections.Pair
public import NullSections.ZeroCap
public import NullSections.ZeroRem

/-!
# The projected density vanishes

The pairing of a fixed measure with measures on null sections tends to zero with the scale.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

private theorem measurable_kernel_avg (N : ℕ) (X : M → I → ℝ) (ν : Measure (I ⊕ M → ℝ)) [SFinite ν] :
    Measurable fun y : I ⊕ M → ℝ ↦ ∫⁻ w, ENNReal.ofReal ((2 : ℝ) ^ (N * dm M) *
      Real.exp (-Real.pi * ((4 : ℝ) ^ N * nsq (PA X (y - w))))) ∂ν := by
  have h1 : Continuous fun q : (I ⊕ M → ℝ) × (I ⊕ M → ℝ) ↦ (2 : ℝ) ^ (N * dm M) *
      Real.exp (-Real.pi * ((4 : ℝ) ^ N * nsq (PA X (q.1 - q.2)))) := by
    have h2 := (continuous_PA X).comp (continuous_fst.sub continuous_snd :
      Continuous fun q : (I ⊕ M → ℝ) × (I ⊕ M → ℝ) ↦ q.1 - q.2)
    unfold nsq
    fun_prop
  exact Measurable.lintegral_prod_right' h1.measurable.ennreal_ofReal

/-- The kernel of the pairing is continuous in the second point. -/
private theorem measurable_kernel_one (N : ℕ) (X : M → I → ℝ) (y : I ⊕ M → ℝ) :
    Measurable fun w : I ⊕ M → ℝ ↦ ENNReal.ofReal ((2 : ℝ) ^ (N * dm M) *
      Real.exp (-Real.pi * ((4 : ℝ) ^ N * nsq (PA X (y - w))))) := by
  have h2 := (continuous_PA X).comp (continuous_const.sub continuous_id :
    Continuous fun w : I ⊕ M → ℝ ↦ y - w)
  have h1 : Continuous fun w : I ⊕ M → ℝ ↦ (2 : ℝ) ^ (N * dm M) *
      Real.exp (-Real.pi * ((4 : ℝ) ^ N * nsq (PA X (y - w)))) := by
    unfold nsq
    fun_prop
  exact h1.measurable.ennreal_ofReal

private theorem pair_glue (N : ℕ) (X : M → I → ℝ) (D : I ⊕ M → L → ℝ)
    (α ρ : Measure ((I ⊕ L) ⊕ M → ℝ)) [SFinite ρ] :
    pair N (glue X D) α ρ = pair N X (α.map (TD D)) (ρ.map (TD D)) := by
  have hT := (continuous_TD D).measurable
  unfold pair
  rw [lintegral_map (measurable_kernel_avg N X _) hT]
  refine lintegral_congr fun x ↦ ?_
  rw [lintegral_map (measurable_kernel_one N X _) hT]
  refine lintegral_congr fun z ↦ ?_
  rw [← TD_sub, PA_TD]

private theorem pair_add (N : ℕ) (X : M → I → ℝ) (α μ ν : Measure (I ⊕ M → ℝ)) [SFinite μ] :
    pair N X α (μ + ν) = pair N X α μ + pair N X α ν := by
  unfold pair
  rw [← lintegral_add_left (measurable_kernel_avg N X μ)]
  exact lintegral_congr fun x ↦ lintegral_add_measure _ _ _

private theorem pair_density (N : ℕ) (X : M → I → ℝ) (α : Measure (I ⊕ M → ℝ))
    (h : (I ⊕ M → ℝ) → ℝ≥0∞) (hm : Measurable h) :
    pair N X α (volume.withDensity h) = ∫⁻ y, plav N X h y ∂α := by
  unfold pair plav
  refine lintegral_congr fun y ↦ ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ hm (measurable_kernel_one N X y)]
  rfl

private theorem measurable_plav (N : ℕ) (X : M → I → ℝ) (h : (I ⊕ M → ℝ) → ℝ≥0∞)
    (hm : Measurable h) : Measurable (plav N X h) := by
  have h1 := measurable_kernel_avg N X (volume.withDensity h)
  convert h1 using 1
  funext y
  rw [lintegral_withDensity_eq_lintegral_mul _ hm (measurable_kernel_one N X y)]
  rfl

/-- The truncated part of the density does not count in the limit. -/
private theorem liminf_le_rem {K : Set ((I ⊕ L) ⊕ M → ℝ)} (hK : IsCompact K) (X : M → I → ℝ)
    (D : I ⊕ M → L → ℝ) (α ρ : Measure ((I ⊕ L) ⊕ M → ℝ)) (hα : α univ ≤ 1) [IsFiniteMeasure ρ]
    (hnull : ∀ᵐ x ∂α, x ∈ nullPts (dm I) K (glue X D)) (g : (I ⊕ M → ℝ) → ℝ≥0∞) (hg : Measurable g)
    (hgK : ∀ w, w ∉ TD D '' K → g w = 0) (hmap : ρ.map (TD D) = volume.withDensity g) (Λ : ℝ≥0) :
    liminf (fun N : ℕ ↦ pair N (glue X D) α ρ) atTop ≤
      ∫⁻ ζ, ‖ft (volume.withDensity fun w ↦ g w - min (g w) Λ) (PAt X ζ)‖ₑ := by
  have hαf : IsFiniteMeasure α := ⟨hα.trans_lt ENNReal.one_lt_top⟩
  have hT := (continuous_TD D).measurable
  let h : (I ⊕ M → ℝ) → ℝ≥0∞ := fun w ↦ min (g w) Λ
  let e : (I ⊕ M → ℝ) → ℝ≥0∞ := fun w ↦ g w - min (g w) Λ
  have hh : Measurable h := hg.min measurable_const
  have he : Measurable e := hg.sub hh
  have hsum : volume.withDensity g = volume.withDensity h + volume.withDensity e := by
    rw [← withDensity_add_left hh]
    congr 1
    funext w
    exact (add_tsub_cancel_of_le (min_le_left _ _)).symm
  have hfin : ∫⁻ w, g w ≠ ∞ := by
    have h1 : ρ.map (TD D) univ = ∫⁻ w, g w := by
      rw [hmap, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    rw [← h1]
    exact measure_ne_top _ _
  have hef : IsFiniteMeasure (volume.withDensity e) := isFiniteMeasure_withDensity
    (ne_top_of_le_ne_top hfin (lintegral_mono fun w ↦ tsub_le_self))
  obtain ⟨R, hR⟩ := (hK.image (continuous_TD D)).isBounded.subset_closedBall 0
  obtain ⟨C, hC, hpl⟩ := plav_le (I := I) (M := M) R
  have hhK : ∀ w, w ∉ TD D '' K → h w = 0 := fun w hw ↦ by simp [h, hgK w hw]
  have hbd : ∀ N y, plav N X h y ≤ Λ * ENNReal.ofReal C := fun N y ↦
    hpl N X h y Λ hh (fun w ↦ min_le_right _ _) fun w hw ↦ hhK w fun h1 ↦ hw (hR h1)
  have hlim : Tendsto (fun N : ℕ ↦ ∫⁻ x, plav N X h (TD D x) ∂α) atTop (𝓝 0) := by
    have h1 := tendsto_lintegral_of_dominated_convergence (μ := α)
      (F := fun (N : ℕ) x ↦ plav N X h (TD D x)) (f := fun _ ↦ 0) (fun _ ↦ Λ * ENNReal.ofReal C)
      (fun N ↦ (measurable_plav N X h hh).comp hT) (fun N ↦ ae_of_all _ fun x ↦ hbd N _)
      (by
        rw [lintegral_const]
        exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
          (measure_ne_top _ _))
      (by
        filter_upwards [hnull] with x hx
        exact plav_tendsto hK X D hx h hh Λ (fun w ↦ min_le_right _ _) hhK)
    rwa [lintegral_zero] at h1
  have hle : ∀ N : ℕ, pair N (glue X D) α ρ ≤ ∫⁻ x, plav N X h (TD D x) ∂α +
      ∫⁻ ζ, ‖ft (volume.withDensity e) (PAt X ζ)‖ₑ := by
    intro N
    have hhf : SFinite (volume.withDensity h) := inferInstance
    rw [pair_glue, hmap, hsum, pair_add, pair_density _ _ _ _ hh,
      lintegral_map (measurable_plav N X h hh) hT]
    refine add_le_add le_rfl (pair_le_ft N X _ _ ?_)
    rwa [Measure.map_apply hT MeasurableSet.univ, preimage_univ]
  have hlim2 := hlim.add_const (∫⁻ ζ, ‖ft (volume.withDensity e) (PAt X ζ)‖ₑ)
  rw [zero_add] at hlim2
  rw [← hlim2.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall hle)

theorem pair_tendsto_zero (b C θ s Cρ : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (hCρ : 0 ≤ Cρ) (h0 : 0 ≤ θ)
    (h2 : θ < dm I) (hs : 2 * dm M + θ < s) (hsp : dm I + dm M < s)
    (hα : dm M + θ < dm I + 1)
    {K : Set ((I ⊕ L) ⊕ M → ℝ)} (hK : IsCompact K)
    (ω : Measure (M → I ⊕ L → ℝ)) [IsFiniteMeasure ω] (hbox : ω (closedBall 0 b)ᶜ = 0)
    (hgr : Growth ω (dm M * dm (I ⊕ L) - θ) C)
    (σ : Kernel (M → I ⊕ L → ℝ) ((I ⊕ L) ⊕ M → ℝ)) (hσ1 : ∀ A, σ A univ ≤ 1)
    (hσK : ∀ A, σ A Kᶜ = 0) (hnull : ∀ᵐ A ∂ω, ∀ᵐ x ∂σ A, x ∈ nullPts (dm I) K A)
    (ρ : Measure ((I ⊕ L) ⊕ M → ℝ)) [IsFiniteMeasure ρ] (hρK : ρ Kᶜ = 0) (hρ : Growth ρ s Cρ) :
    ∀ᵐ A ∂ω, Tendsto (fun N : ℕ ↦ pair N A (σ A) ρ) atTop (𝓝 0) := by
  have hm0 : 0 ≤ dm M := Nat.cast_nonneg _
  have hl0 : 0 ≤ dm L := Nat.cast_nonneg _
  have hIL : dm (I ⊕ L) = dm I + dm L := by simp [dm]
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hρR : ρ (closedBall 0 R)ᶜ = 0 := measure_mono_null (compl_subset_compl.2 hR) hρK
  obtain ⟨θ₁, hθ1, hθ2⟩ := exists_between
    (show θ < min (min (dm I) (s - 2 * dm M)) (dm I + 1 - dm M) from
      lt_min (lt_min h2 (by linarith)) (by linarith))
  obtain ⟨⟨hθ3, hθ4⟩, hθ5⟩ : (θ₁ < dm I ∧ θ₁ < s - 2 * dm M) ∧ θ₁ < dm I + 1 - dm M := by
    simpa only [lt_min_iff] using hθ2
  obtain ⟨β, hβ1, hβ2⟩ := exists_between
    (show max (dm M - dm I + θ₁) 0 < min (s - (dm I + dm M)) 1 from
      max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) one_pos))
  obtain ⟨hβ3, hβ4⟩ := max_lt_iff.1 hβ1
  obtain ⟨hβ5, hβ6⟩ := lt_min_iff.1 hβ2
  obtain ⟨ωN, b', hNf, hNb, hNg, hNb', -, hNn, hNc⟩ :=
    slice_one (L := L) b C θ θ₁ hb hC h0 hθ1 hθ3 ω hbox hgr
  have hσf : IsFiniteKernel σ := ⟨⟨1, ENNReal.one_lt_top, hσ1⟩⟩
  obtain ⟨C', R', hC', hcap⟩ := cap_supp (I := I) (L := L) (M := M) (max b' 1) s β Cρ
    (lt_max_of_lt_right one_pos) hCρ hsp hβ4 hβ5 (by linarith) hK
  obtain ⟨g, hg, hgK, hgR, hgmap, hg2, hgcap⟩ := hcap ρ inferInstance hρK hρ
  let G : (M → I ⊕ L → ℝ) → ℝ≥0∞ := fun A ↦ liminf (fun N : ℕ ↦ pair N A (σ A) ρ) atTop
  have hG : Measurable G := Measurable.liminf fun N ↦ measurable_pair N σ ρ
  have hmain : ∀ᵐ A ∂ω, G A = 0 := by
    refine hNc G hG fun N ↦ ?_
    have hnull' := hNn _ hnull N
    have hzero : ∫⁻ D in closedBall (0 : I ⊕ M → L → ℝ) (max b' 1),
        ∫⁻ X, G (glue X D) ∂(ωN N D) = 0 := by
      have hle : ∀ n : ℕ, ∫⁻ D in closedBall (0 : I ⊕ M → L → ℝ) (max b' 1),
          ∫⁻ X, G (glue X D) ∂(ωN N D) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        intro n
        have hfin : ∀ᵐ D ∂(volume.restrict (closedBall (0 : I ⊕ M → L → ℝ) (max b' 1))),
            ∫⁻ w, g (D, w) ≠ ∞ := by
          filter_upwards [hgmap] with D hD
          have h1 : ρ.map (TD D) univ = ∫⁻ w, g (D, w) := by
            rw [hD, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
          rw [← h1]
          exact measure_ne_top _ _
        obtain ⟨Λ, hΛ⟩ := rem_small b (max b' 1) N θ₁ β R' C' hb (Nat.cast_nonneg _)
          (h0.trans hθ1.le) hθ3 hβ3 (ωN N) (hNb N) (hNg N) g hg hgR hfin hg2 hgcap
          (1 / ((n : ℝ) + 1)) (by positivity)
        refine le_trans (lintegral_mono_ae ?_) hΛ
        filter_upwards [hgmap, ae_restrict_of_ae hnull'] with D hD hD2
        refine lintegral_mono_ae ?_
        filter_upwards [hD2] with X hX
        exact liminf_le_rem hK X D (σ (glue X D)) ρ (hσ1 _) hX (fun w ↦ g (D, w))
          (hg.comp measurable_prodMk_left) (hgK D) hD Λ
      have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rwa [ENNReal.ofReal_zero] at this
      exact le_antisymm (ge_of_tendsto' hlim hle) bot_le
    have hgl : Measurable fun q : (I ⊕ M → L → ℝ) × (M → I → ℝ) ↦ G (glue q.2 q.1) :=
      hG.comp (continuous_glue₂.measurable.comp (measurable_snd.prodMk measurable_fst))
    have hglX : Measurable fun D ↦ ∫⁻ X, G (glue X D) ∂(ωN N D) :=
      Measurable.lintegral_kernel_prod_right' hgl
    have h3 := (ae_restrict_iff' isClosed_closedBall.measurableSet).1
      ((lintegral_eq_zero_iff hglX).1 hzero)
    filter_upwards [h3] with D hD
    by_cases hDb : D ∈ closedBall (0 : I ⊕ M → L → ℝ) (max b' 1)
    · exact (lintegral_eq_zero_iff (hgl.comp measurable_prodMk_left)).1 (hD hDb)
    · rw [hNb' N D fun h ↦ hDb (closedBall_subset_closedBall (le_max_left _ _) h)]
      simp
  filter_upwards [hmain, pair_converges b C θ s Cρ R hb hC hCρ h0 (by linarith) hs ω hbox hgr σ hσ1
    ρ hρR hρ] with A hA hA2
  obtain ⟨c, hc⟩ := hA2
  have : c = 0 := hc.liminf_eq.symm.trans hA
  rwa [this] at hc

end NullSec
