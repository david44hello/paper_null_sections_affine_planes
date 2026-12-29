-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.CapDensity
public import NullSections.CapTrunc

/-!
# Truncated densities

The projections of a measure to the intermediate space have densities, and truncation keeps their Fourier decay.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

theorem cap (b R s β C : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (hs : dm I + dm M < s) (hβ : 0 < β)
    (hβs : β < s - (dm I + dm M)) (hβ2 : β < 2) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ ρ : Measure ((I ⊕ L) ⊕ M → ℝ), IsFiniteMeasure ρ →
      ρ (closedBall 0 R)ᶜ = 0 → Growth ρ s C →
      ∃ g : (I ⊕ M → L → ℝ) × (I ⊕ M → ℝ) → ℝ≥0∞, Measurable g ∧
        (∀ᵐ D ∂(volume.restrict (closedBall (0 : I ⊕ M → L → ℝ) b)),
          ρ.map (TD D) = volume.withDensity fun w ↦ g (D, w)) ∧
        ∫⁻ D in closedBall (0 : I ⊕ M → L → ℝ) b, ∫⁻ w, g (D, w) ^ 2 ≤ ENNReal.ofReal C' ∧
        ∀ Λ : ℝ≥0∞, ∫⁻ D in closedBall (0 : I ⊕ M → L → ℝ) b,
          ∫⁻ ξ, ‖ft (volume.withDensity fun w ↦ min (g (D, w)) Λ) ξ‖ₑ ^ 2 *
            ENNReal.ofReal ((1 + ‖ξ‖) ^ β) ≤ ENNReal.ofReal C' := by
  obtain ⟨C₁, hC₁, h1⟩ := avg_energy (L := L) b R s β C hb hC hs hβ hβs
  obtain ⟨C₃, hC₃, h3⟩ := trunc_le (ι := I ⊕ M) β hβ hβ2
  refine ⟨C₁ + C₃ * C₁, by positivity, fun ρ hρf hρR hρ ↦ ?_⟩
  have hA := h1 ρ hρf hρR hρ
  have hle : ∀ D : I ⊕ M → L → ℝ, ∫⁻ ξ, ‖ft (ρ.map (TD D)) ξ‖ₑ ^ 2 ≤
      ∫⁻ ξ, ‖ft (ρ.map (TD D)) ξ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ξ‖) ^ β) := fun D ↦ by
    refine lintegral_mono fun ξ ↦ le_mul_of_one_le_right bot_le ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by linarith [norm_nonneg ξ]) hβ.le)
  have hcont : Continuous fun p : (I ⊕ M → L → ℝ) × (I ⊕ M → ℝ) ↦ ft (ρ.map (TD p.1)) p.2 := by
    simp only [ft_map_TD]
    refine (continuous_ft ρ).comp (continuous_pi fun i ↦ ?_)
    rcases i with (i | l) | a <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have hmeas : Measurable fun D : I ⊕ M → L → ℝ ↦
      ∫⁻ ξ, ‖ft (ρ.map (TD D)) ξ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ξ‖) ^ β) := by
    refine Measurable.lintegral_prod_right' (f := fun p : (I ⊕ M → L → ℝ) × (I ⊕ M → ℝ) ↦
      ‖ft (ρ.map (TD p.1)) p.2‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖p.2‖) ^ β)) ?_
    exact (hcont.measurable.enorm.pow_const 2).mul (by fun_prop)
  have hae : ∀ᵐ D ∂(volume.restrict (closedBall (0 : I ⊕ M → L → ℝ) b)),
      ∫⁻ ξ, ‖ft (ρ.map (TD D)) ξ‖ₑ ^ 2 ≠ ∞ := by
    filter_upwards [ae_lt_top hmeas (hA.trans_lt ENNReal.ofReal_lt_top).ne] with D hD
    exact ((hle D).trans_lt hD).ne
  have hTD : ∀ D : I ⊕ M → L → ℝ, IsFiniteMeasure (ρ.map (TD D)) := fun D ↦
    Measure.isFiniteMeasure_map ρ _
  obtain ⟨g, hg, hgD⟩ := joint_density b ρ (by
    filter_upwards [hae] with D hD using ac_of_ft _ hD)
  have hgint : ∀ D, ρ.map (TD D) = volume.withDensity (fun w ↦ g (D, w)) →
      ∫⁻ w, g (D, w) ≠ ∞ := fun D hD ↦ by
    have h := measure_ne_top (ρ.map (TD D)) univ
    rwa [hD, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have hgm : ∀ D, Measurable fun w ↦ g (D, w) := fun D ↦ hg.comp measurable_prodMk_left
  refine ⟨g, hg, hgD, ?_, fun Λ ↦ ?_⟩
  · calc ∫⁻ D in closedBall (0 : I ⊕ M → L → ℝ) b, ∫⁻ w, g (D, w) ^ 2
        ≤ ∫⁻ D in closedBall (0 : I ⊕ M → L → ℝ) b, ∫⁻ ξ, ‖ft (ρ.map (TD D)) ξ‖ₑ ^ 2 *
            ENNReal.ofReal ((1 + ‖ξ‖) ^ β) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hgD] with D hD
          rw [← plancherel_withDensity _ (hgm D) (hgint D hD), ← hD]
          exact hle D
      _ ≤ ENNReal.ofReal (C₁ + C₃ * C₁) :=
          hA.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity)))
  · calc _ ≤ ∫⁻ D in closedBall (0 : I ⊕ M → L → ℝ) b, ENNReal.ofReal C₃ *
            ∫⁻ ξ, ‖ft (ρ.map (TD D)) ξ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ξ‖) ^ β) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hgD] with D hD
          rw [hD]
          exact h3 _ (hgm D) (hgint D hD) Λ
      _ = ENNReal.ofReal C₃ * ∫⁻ D in closedBall (0 : I ⊕ M → L → ℝ) b,
            ∫⁻ ξ, ‖ft (ρ.map (TD D)) ξ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ξ‖) ^ β) :=
          lintegral_const_mul _ hmeas
      _ ≤ ENNReal.ofReal C₃ * ENNReal.ofReal C₁ := by gcongr
      _ ≤ ENNReal.ofReal (C₁ + C₃ * C₁) := by
          rw [← ENNReal.ofReal_mul hC₃.le]
          exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The same for a measure on a compact set, with densities that vanish outside its projection. -/
theorem cap_supp (b s β C : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (hs : dm I + dm M < s) (hβ : 0 < β)
    (hβs : β < s - (dm I + dm M)) (hβ2 : β < 2) {K : Set ((I ⊕ L) ⊕ M → ℝ)} (hK : IsCompact K) :
    ∃ C' R' : ℝ, 0 < C' ∧ ∀ ρ : Measure ((I ⊕ L) ⊕ M → ℝ), IsFiniteMeasure ρ →
      ρ Kᶜ = 0 → Growth ρ s C →
      ∃ g : (I ⊕ M → L → ℝ) × (I ⊕ M → ℝ) → ℝ≥0∞, Measurable g ∧
        (∀ D w, w ∉ TD D '' K → g (D, w) = 0) ∧ (∀ D w, w ∉ closedBall 0 R' → g (D, w) = 0) ∧
        (∀ᵐ D ∂(volume.restrict (closedBall (0 : I ⊕ M → L → ℝ) b)),
          ρ.map (TD D) = volume.withDensity fun w ↦ g (D, w)) ∧
        ∫⁻ D in closedBall (0 : I ⊕ M → L → ℝ) b, ∫⁻ w, g (D, w) ^ 2 ≤ ENNReal.ofReal C' ∧
        ∀ Λ : ℝ≥0∞, ∫⁻ D in closedBall (0 : I ⊕ M → L → ℝ) b,
          ∫⁻ ξ, ‖ft (volume.withDensity fun w ↦ min (g (D, w)) Λ) ξ‖ₑ ^ 2 *
            ENNReal.ofReal ((1 + ‖ξ‖) ^ β) ≤ ENNReal.ofReal C' := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨C', hC', hcap⟩ := cap (I := I) (L := L) (M := M) b R s β C hb hC hs hβ hβs hβ2
  set E : Set ((I ⊕ M → L → ℝ) × (I ⊕ M → ℝ)) :=
    (fun p : (I ⊕ M → L → ℝ) × ((I ⊕ L) ⊕ M → ℝ) ↦ (p.1, TD p.1 p.2)) ''
      (closedBall 0 b ×ˢ K) with hE
  have hEc : IsCompact E := ((isCompact_closedBall _ _).prod hK).image
    (continuous_fst.prodMk continuous_TD₂)
  obtain ⟨R', hR'⟩ := (hEc.image continuous_snd).isBounded.subset_closedBall 0
  refine ⟨C', R', hC', fun ρ hρ hρK hg ↦ ?_⟩
  have hρR : ρ (closedBall 0 R)ᶜ = 0 := measure_mono_null (compl_subset_compl.2 hR) hρK
  obtain ⟨g, hgm, hg1, hg2, hg3⟩ := hcap ρ hρ hρR hg
  have hEm : MeasurableSet E := hEc.isClosed.measurableSet
  have hin : ∀ D w, (D, w) ∈ E → w ∈ TD D '' K := by
    rintro D w ⟨⟨D', z⟩, ⟨-, hz⟩, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨z, hz, rfl⟩
  have hae : ∀ᵐ D ∂(volume.restrict (closedBall (0 : I ⊕ M → L → ℝ) b)),
      (fun w ↦ g (D, w)) =ᵐ[volume] fun w ↦ E.indicator g (D, w) := by
    filter_upwards [hg1, ae_restrict_mem isClosed_closedBall.measurableSet] with D hD hDb
    have hKD : MeasurableSet (TD D '' K)ᶜ :=
      (hK.image (continuous_TD D)).isClosed.measurableSet.compl
    have h1 : ρ.map (TD D) (TD D '' K)ᶜ = 0 := by
      rw [Measure.map_apply (continuous_TD D).measurable hKD]
      rw [preimage_compl]
      exact measure_mono_null (compl_subset_compl.2 (subset_preimage_image _ _)) hρK
    have hgD : Measurable fun w ↦ g (D, w) := hgm.comp measurable_prodMk_left
    rw [hD, withDensity_apply _ hKD, lintegral_eq_zero_iff hgD] at h1
    filter_upwards [(ae_restrict_iff' hKD).1 h1] with w hw
    by_cases h2 : (D, w) ∈ E
    · rw [indicator_of_mem h2]
    · rw [indicator_of_notMem h2]
      refine hw fun h3 ↦ h2 ?_
      obtain ⟨z, hz, rfl⟩ := h3
      exact ⟨(D, z), ⟨hDb, hz⟩, rfl⟩
  refine ⟨E.indicator g, hgm.indicator hEm, fun D w hw ↦ ?_, fun D w hw ↦ ?_, ?_, ?_, fun Λ ↦ ?_⟩
  · exact indicator_of_notMem (fun h ↦ hw (hin D w h)) _
  · exact indicator_of_notMem (fun h ↦ hw (hR' ⟨_, h, rfl⟩)) _
  · filter_upwards [hg1, hae] with D h1 h2
    rw [h1, withDensity_congr_ae h2]
  · refine le_trans (lintegral_mono fun D ↦ lintegral_mono fun w ↦ ?_) hg2
    exact pow_le_pow_left' (indicator_le_self _ _ _) 2
  · refine le_trans (lintegral_mono_ae ?_) (hg3 Λ)
    filter_upwards [hae] with D h2
    have h3 : (fun w ↦ min (E.indicator g (D, w)) Λ) =ᵐ[volume] fun w ↦ min (g (D, w)) Λ := by
      filter_upwards [h2] with w hw
      rw [hw]
    rw [withDensity_congr_ae h3]

end NullSec
