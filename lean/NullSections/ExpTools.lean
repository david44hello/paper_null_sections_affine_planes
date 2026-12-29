-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.ExpUpper
public import NullSections.ExpLower

/-!
# Masses of cubes for a family of measures

Joint measurability of the masses of cubes, restrictions of a family of measures to a set of samples,
and the estimate for the samples with too large masses in one such set.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

theorem measurable_cellN (N : ℕ) : Measurable (cell N : (ι → ℝ) → ι → ℤ) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  exact Int.measurable_floor.comp ((measurable_pi_apply i).const_mul _)

theorem measurable_cubeMass (μ : Measure (ι → ℝ)) (N : ℕ) : Measurable fun x ↦ μ (cube N x) :=
  (Measurable.of_discrete (f := fun q : ι → ℤ ↦ μ {w | cell N w = q})).comp (measurable_cellN N)

theorem measurable_kernelMass {Y : Type*} [MeasurableSpace Y] (σ : Kernel Y (ι → ℝ))
    [IsFiniteKernel σ] (N : ℕ) : Measurable fun q : Y × (ι → ℝ) ↦ σ q.1 (cube N q.2) := by
  have ht : MeasurableSet {r : (Y × (ι → ℝ)) × (ι → ℝ) | cell N r.2 = cell N r.1.2} :=
    measurableSet_eq_fun ((measurable_cellN N).comp measurable_snd)
      ((measurable_cellN N).comp (measurable_snd.comp measurable_fst))
  exact Kernel.measurable_kernel_prodMk_left
    (κ := σ.comap (Prod.fst : Y × (ι → ℝ) → Y) measurable_fst) ht

theorem measurable_projMass (σ : Kernel (M → κ → ℝ) (κ ⊕ M → ℝ)) [IsFiniteKernel σ] (N : ℕ) :
    Measurable fun q : (M → κ → ℝ) × (κ ⊕ M → ℝ) ↦
      ((σ q.1).map (PA q.1)) (cube N (PA q.1 q.2)) := by
  have h1 : Measurable fun r : ((M → κ → ℝ) × (κ ⊕ M → ℝ)) × (κ ⊕ M → ℝ) ↦ PA r.1.1 r.2 :=
    continuous_PA₂.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable fun r : ((M → κ → ℝ) × (κ ⊕ M → ℝ)) × (κ ⊕ M → ℝ) ↦ PA r.1.1 r.1.2 :=
    continuous_PA₂.measurable.comp measurable_fst
  have ht : MeasurableSet {r : ((M → κ → ℝ) × (κ ⊕ M → ℝ)) × (κ ⊕ M → ℝ) |
      cell N (PA r.1.1 r.2) = cell N (PA r.1.1 r.1.2)} :=
    measurableSet_eq_fun ((measurable_cellN N).comp h1) ((measurable_cellN N).comp h2)
  have h3 := Kernel.measurable_kernel_prodMk_left
    (κ := σ.comap (Prod.fst : (M → κ → ℝ) × (κ ⊕ M → ℝ) → _) measurable_fst) ht
  convert h3 using 1
  funext q
  have hm : MeasurableSet (cube N (PA q.1 q.2)) := measurable_cellN N (measurableSet_singleton _)
  rw [Measure.map_apply (continuous_PA q.1).measurable hm]
  rfl

/-- The restriction of a family of measures to a set of samples. -/
theorem exists_kernel_restrict {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (σ : Kernel Y Z) [IsFiniteKernel σ] (S : Set (Y × Z)) (hS : MeasurableSet S) :
    ∃ σ' : Kernel Y Z, ∀ a, σ' a = (σ a).restrict (Prod.mk a ⁻¹' S) := by
  let w : Y → Z → ℝ≥0∞ := fun a x ↦ S.indicator (fun _ ↦ 1) (a, x)
  have hw : Measurable (Function.uncurry w) := measurable_const.indicator hS
  refine ⟨σ.withDensity w, fun a ↦ ?_⟩
  have h2 : w a = (Prod.mk a ⁻¹' S).indicator 1 := rfl
  have h3 : MeasurableSet (Prod.mk a ⁻¹' S) := measurable_prodMk_left hS
  rw [Kernel.withDensity_apply _ hw, h2, withDensity_indicator_one h3]

theorem bind_le {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] (ω : Measure Y)
    (σ σ' : Kernel Y Z) (h : ∀ a, σ' a ≤ σ a) : ω.bind σ' ≤ ω.bind σ := by
  refine Measure.le_iff.2 fun S hS ↦ ?_
  rw [Measure.bind_apply hS σ'.measurable.aemeasurable, Measure.bind_apply hS σ.measurable.aemeasurable]
  exact lintegral_mono fun a ↦ h a S

theorem bind_univ_le {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] (ω : Measure Y)
    (σ : Kernel Y Z) (h : ∀ a, σ a univ ≤ 1) : (ω.bind σ) univ ≤ ω univ := by
  rw [Measure.bind_apply MeasurableSet.univ σ.measurable.aemeasurable]
  exact (lintegral_mono h).trans (by rw [lintegral_const, one_mul])

/-- The mass of a set of samples inside another one. -/
private theorem comp_restrict {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] (ω : Measure Y)
    [IsFiniteMeasure ω] (σ σ' : Kernel Y Z) [IsFiniteKernel σ] (S E : Set (Y × Z))
    (hS : MeasurableSet S) (hE : MeasurableSet E)
    (hσ' : ∀ a, σ' a = (σ a).restrict (Prod.mk a ⁻¹' S)) :
    (ω ⊗ₘ σ) (S ∩ E) = ∫⁻ a, σ' a (Prod.mk a ⁻¹' E) ∂ω := by
  rw [Measure.compProd_apply (hS.inter hE)]
  refine lintegral_congr fun a ↦ ?_
  rw [hσ', Measure.restrict_apply (measurable_prodMk_left hE), preimage_inter, inter_comm]

/-- The samples of one set for which the product of the masses is too large. -/
theorem bad_class (ω : Measure (M → κ → ℝ)) [IsFiniteMeasure ω]
    (σ σ' : Kernel (M → κ → ℝ) (κ ⊕ M → ℝ)) [IsFiniteKernel σ] (hσ1 : ∀ A, σ A univ ≤ 1)
    (S : Set ((M → κ → ℝ) × (κ ⊕ M → ℝ))) (hS : MeasurableSet S)
    (hσ' : ∀ A, σ' A = (σ A).restrict (Prod.mk A ⁻¹' S)) (N : ℕ) (ρ T J : ℝ≥0∞) (hρ0 : ρ ≠ 0)
    (hρ1 : ρ ≠ ∞) (hT0 : T ≠ 0) (hT1 : T ≠ ∞)
    (hJ : ∫⁻ A, ∫⁻ x, (ω.bind σ') (cube N x) * ((σ' A).map (PA A)) (cube N (PA A x)) /
      σ A (cube N x) ∂(σ' A) ∂ω ≤ J) :
    (ω ⊗ₘ σ) (S ∩ {q | T * σ q.1 (cube N q.2) <
      (ω.bind σ) (cube N q.2) * ((σ q.1).map (PA q.1)) (cube N (PA q.1 q.2))}) ≤
      ρ * ω univ + ρ * ω univ + J / (ρ ^ 2 * T) := by
  have hle : ∀ A, σ' A ≤ σ A := fun A ↦ by rw [hσ']; exact Measure.restrict_le_self
  have hσf : IsFiniteKernel σ' := ⟨⟨1, ENNReal.one_lt_top, fun A ↦ (hle A univ).trans (hσ1 A)⟩⟩
  set μ := ω.bind σ with hμ
  set μ' := ω.bind σ' with hμ'
  have hμle : μ' ≤ μ := bind_le ω σ σ' hle
  have hμu : μ univ ≤ ω univ := bind_univ_le ω σ hσ1
  have hμf : IsFiniteMeasure μ := ⟨hμu.trans_lt (measure_lt_top _ _)⟩
  have hPA : ∀ A : M → κ → ℝ, Measurable (PA A) := fun A ↦ (continuous_PA A).measurable
  have hf := measurable_kernelMass σ N
  have hp := measurable_projMass σ N
  have hp' := measurable_projMass σ' N
  have hq : Measurable fun q : (M → κ → ℝ) × (κ ⊕ M → ℝ) ↦ μ (cube N q.2) :=
    (measurable_cubeMass μ N).comp measurable_snd
  have hq' : Measurable fun q : (M → κ → ℝ) × (κ ⊕ M → ℝ) ↦ μ' (cube N q.2) :=
    (measurable_cubeMass μ' N).comp measurable_snd
  let F : (M → κ → ℝ) × (κ ⊕ M → ℝ) → ℝ≥0∞ := fun q ↦
    μ' (cube N q.2) * ((σ' q.1).map (PA q.1)) (cube N (PA q.1 q.2)) / σ q.1 (cube N q.2)
  have hF : Measurable F := (hq'.mul hp').div hf
  let E₁ : Set ((M → κ → ℝ) × (κ ⊕ M → ℝ)) := {q | μ' (cube N q.2) < ρ * μ (cube N q.2)}
  let E₂ : Set ((M → κ → ℝ) × (κ ⊕ M → ℝ)) := {q |
    ((σ' q.1).map (PA q.1)) (cube N (PA q.1 q.2)) <
      ρ * ((σ q.1).map (PA q.1)) (cube N (PA q.1 q.2))}
  let E₃ : Set ((M → κ → ℝ) × (κ ⊕ M → ℝ)) := {q | ρ ^ 2 * T ≤ F q}
  have hE₁ : MeasurableSet E₁ := measurableSet_lt hq' (hq.const_mul _)
  have hE₂ : MeasurableSet E₂ := measurableSet_lt hp' (hp.const_mul _)
  have hE₃ : MeasurableSet E₃ := measurableSet_le measurable_const hF
  have hsub : S ∩ {q | T * σ q.1 (cube N q.2) <
      μ (cube N q.2) * ((σ q.1).map (PA q.1)) (cube N (PA q.1 q.2))} ⊆
        (S ∩ E₁) ∪ (S ∩ E₂) ∪ (S ∩ E₃) := by
    rintro q ⟨hqS, hqT⟩
    by_cases h1 : q ∈ E₁
    · exact Or.inl (Or.inl ⟨hqS, h1⟩)
    by_cases h2 : q ∈ E₂
    · exact Or.inl (Or.inr ⟨hqS, h2⟩)
    refine Or.inr ⟨hqS, ?_⟩
    have h1' : ρ * μ (cube N q.2) ≤ μ' (cube N q.2) := not_lt.1 h1
    have h2' : ρ * ((σ q.1).map (PA q.1)) (cube N (PA q.1 q.2)) ≤
      ((σ' q.1).map (PA q.1)) (cube N (PA q.1 q.2)) := not_lt.1 h2
    have h3 : ρ ^ 2 * (μ (cube N q.2) * ((σ q.1).map (PA q.1)) (cube N (PA q.1 q.2))) ≤
        μ' (cube N q.2) * ((σ' q.1).map (PA q.1)) (cube N (PA q.1 q.2)) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul' h1' h2')
      ring
    have h4 : T * σ q.1 (cube N q.2) <
      μ (cube N q.2) * ((σ q.1).map (PA q.1)) (cube N (PA q.1 q.2)) := hqT
    have h5 : μ' (cube N q.2) * ((σ' q.1).map (PA q.1)) (cube N (PA q.1 q.2)) ≠ 0 := by
      intro h6
      rw [h6, nonpos_iff_eq_zero, mul_eq_zero] at h3
      rcases h3 with h3 | h3
      · exact hρ0 (pow_eq_zero_iff two_ne_zero |>.1 h3)
      · rw [h3] at h4
        exact not_lt_bot h4
    change ρ ^ 2 * T ≤ _ / _
    rw [ENNReal.le_div_iff_mul_le (Or.inr h5) (Or.inl (measure_ne_top _ _)), mul_assoc]
    exact (mul_le_mul_right h4.le _).trans h3
  have hb1 : (ω ⊗ₘ σ) (S ∩ E₁) ≤ ρ * ω univ := by
    have hEx : MeasurableSet {x : κ ⊕ M → ℝ | μ' (cube N x) < ρ * μ (cube N x)} :=
      measurableSet_lt (measurable_cubeMass μ' N) ((measurable_cubeMass μ N).const_mul _)
    rw [comp_restrict ω σ σ' S E₁ hS hE₁ hσ']
    have h1 : ∫⁻ A, σ' A (Prod.mk A ⁻¹' E₁) ∂ω = μ' {x | μ' (cube N x) < ρ * μ (cube N x)} :=
      (Measure.bind_apply hEx σ'.measurable.aemeasurable).symm
    rw [h1]
    obtain ⟨C₄, -, hl⟩ := light_cubes (ι := κ ⊕ M) 0
    exact ((hl μ μ' hμf hμle N ρ).1).trans (mul_le_mul_right hμu _)
  have hb2 : (ω ⊗ₘ σ) (S ∩ E₂) ≤ ρ * ω univ := by
    rw [comp_restrict ω σ σ' S E₂ hS hE₂ hσ', ← lintegral_const]
    refine lintegral_mono fun A ↦ ?_
    obtain ⟨C₄, -, hl⟩ := light_cubes (ι := M) 0
    have hEy : MeasurableSet {y : M → ℝ | ((σ' A).map (PA A)) (cube N y) <
        ρ * ((σ A).map (PA A)) (cube N y)} :=
      measurableSet_lt (measurable_cubeMass _ N) ((measurable_cubeMass _ N).const_mul _)
    have h1 := (hl ((σ A).map (PA A)) ((σ' A).map (PA A)) inferInstance
      (Measure.map_mono (hle A) (hPA A)) N ρ).1
    rw [Measure.map_apply (hPA A) hEy, Measure.map_apply (hPA A) MeasurableSet.univ,
      preimage_univ] at h1
    exact h1.trans (mul_le_of_le_one_right bot_le (hσ1 A))
  have hb3 : (ω ⊗ₘ σ) (S ∩ E₃) ≤ J / (ρ ^ 2 * T) := by
    have hc0 : ρ ^ 2 * T ≠ 0 := mul_ne_zero (pow_ne_zero _ hρ0) hT0
    have hc1 : ρ ^ 2 * T ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top hρ1) hT1
    rw [comp_restrict ω σ σ' S E₃ hS hE₃ hσ']
    calc _ ≤ ∫⁻ A, (∫⁻ x, F (A, x) ∂(σ' A)) / (ρ ^ 2 * T) ∂ω := lintegral_mono fun A ↦
          meas_ge_le_lintegral_div (hF.comp measurable_prodMk_left).aemeasurable hc0 hc1
      _ = (∫⁻ A, ∫⁻ x, F (A, x) ∂(σ' A) ∂ω) / (ρ ^ 2 * T) := by
          simp only [div_eq_mul_inv]
          exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hc0)
      _ ≤ _ := ENNReal.div_le_div_right hJ _
  calc _ ≤ (ω ⊗ₘ σ) ((S ∩ E₁) ∪ (S ∩ E₂) ∪ (S ∩ E₃)) := measure_mono hsub
    _ ≤ (ω ⊗ₘ σ) (S ∩ E₁) + (ω ⊗ₘ σ) (S ∩ E₂) + (ω ⊗ₘ σ) (S ∩ E₃) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hb1 hb2) hb3

/-- The integral of the quotient of masses for one set of samples. -/
theorem class_energy (b C θ R β s : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (h0 : 0 ≤ θ) (h2 : θ < dm κ)
    (hβ1 : 2 * dm M + θ < β) (hβ2 : β < 2 * dm M + 4 + θ) (hs : 2 * dm M + θ < s) :
    ∃ C₅ : ℝ, 0 < C₅ ∧ ∀ ω : Measure (M → κ → ℝ), IsFiniteMeasure ω → ω (closedBall 0 b)ᶜ = 0 →
      Growth ω (dm M * dm κ - θ) C →
      ∀ σ σ' : Kernel (M → κ → ℝ) (κ ⊕ M → ℝ), (∀ A, σ A univ ≤ 1) →
        (∀ A, σ A (closedBall 0 R)ᶜ = 0) → (∀ A, σ' A ≤ σ A) →
        (∀ᵐ A ∂ω, Tendsto (fun N : ℕ ↦ pair N A (σ A) (ω.bind σ')) atTop (𝓝 0)) →
      ∀ (P Q : ℕ → ℝ≥0∞) (H : ℕ) (B B' : ℝ), 0 ≤ B → 0 ≤ B' →
        (∀ l y, (ω.bind σ') (cube l y) ≤ Q l) →
        (∀ᵐ A ∂ω, ∀ l y, (σ' A).map (PA A) (cube l y) ≤ P l) →
        (∀ l ≤ H, Q l * P l ≤ ENNReal.ofReal (B * (2 : ℝ) ^ (-(β * l)))) →
        (∀ l, H < l → Q l * P l ≤ ENNReal.ofReal (B' * (2 : ℝ) ^ (-(s * l)))) →
      ∀ N : ℕ, ∫⁻ A, ∫⁻ x, (ω.bind σ') (cube N x) * ((σ' A).map (PA A)) (cube N (PA A x)) /
        σ A (cube N x) ∂(σ' A) ∂ω ≤
          ENNReal.ofReal (C₅ * (√B * (2 : ℝ) ^ (-((β - θ) / 2 * N)) +
            √B' * (2 : ℝ) ^ (-(((s - θ) / 2 - dm M) * H)))) * ω univ := by
  obtain ⟨C₂, hC₂, hup⟩ := pair_upper (M := M) (κ := κ) b C θ R β s hb hC h0 h2 hβ1 hβ2 hs
  obtain ⟨C₃, hC₃, hlo⟩ := pair_lower (M := M) (κ := κ) b hb
  have hm : 0 ≤ dm M := Nat.cast_nonneg _
  refine ⟨C₃ * C₂, by positivity, ?_⟩
  intro ω hω hbox hg σ σ' hσ1 hσR hle hlim P Q H B B' hB hB' hQ hP hl hh N
  have hσ1' : ∀ A, σ' A univ ≤ 1 := fun A ↦ (hle A univ).trans (hσ1 A)
  have hσf : ∀ A, IsFiniteMeasure (σ A) := fun A ↦ ⟨(hσ1 A).trans_lt ENNReal.one_lt_top⟩
  have hμu : (ω.bind σ') univ ≤ ω univ := bind_univ_le ω σ' hσ1'
  have hμf : IsFiniteMeasure (ω.bind σ') := ⟨hμu.trans_lt (measure_lt_top _ _)⟩
  have hlim' : ∀ᵐ A ∂ω, Tendsto (fun N : ℕ ↦ pair N A (σ' A) (ω.bind σ')) atTop (𝓝 0) := by
    filter_upwards [hlim] with A hA
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA (fun _ ↦ bot_le)
      fun N ↦ lintegral_mono' (hle A) le_rfl
  have hI := hup ω hω hbox hg σ' hσ1' (fun A ↦ le_antisymm ((hle A _).trans (hσR A).le) bot_le) hlim'
    P Q H B B' hB hB' hQ hP hl hh N
  calc _ ≤ ∫⁻ A, ENNReal.ofReal (C₃ * 2 ^ (-(N * dm M))) * pair N A (σ' A) (ω.bind σ') ∂ω := by
        refine lintegral_mono_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hbox] with A hA
        exact hlo A (not_not.1 hA) (σ A) (σ' A) _ (hσf A) hμf (hle A) N
    _ = ENNReal.ofReal (C₃ * 2 ^ (-(N * dm M))) * ∫⁻ A, pair N A (σ' A) (ω.bind σ') ∂ω :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C₃ * 2 ^ (-(N * dm M))) *
          (ENNReal.ofReal (C₂ * (√B * (2 : ℝ) ^ (-((β - θ) / 2 - dm M) * N) +
            √B' * (2 : ℝ) ^ (-((s - θ) / 2 - dm M) * H))) * ω univ) :=
        mul_le_mul_right (hI.trans (mul_le_mul_right hμu _)) _
    _ ≤ _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
        have e1 : (2 : ℝ) ^ (-(N * dm M)) * (2 : ℝ) ^ (-((β - θ) / 2 - dm M) * N) =
            2 ^ (-((β - θ) / 2 * N)) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        have e2 : (2 : ℝ) ^ (-(N * dm M)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by nlinarith)
        have e3 : (2 : ℝ) ^ (-(N * dm M)) * (2 : ℝ) ^ (-((s - θ) / 2 - dm M) * H) ≤
            2 ^ (-(((s - θ) / 2 - dm M) * H)) := by
          rw [neg_mul]
          exact mul_le_of_le_one_left (by positivity) e2
        calc _ = C₃ * C₂ * (√B * ((2 : ℝ) ^ (-(N * dm M)) * (2 : ℝ) ^ (-((β - θ) / 2 - dm M) * N)) +
              √B' * ((2 : ℝ) ^ (-(N * dm M)) * (2 : ℝ) ^ (-((s - θ) / 2 - dm M) * H))) := by ring
          _ ≤ _ := by rw [e1]; gcongr

end NullSec
