-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.SliceEnergy
public import NullSections.SliceAC
public import NullSections.SliceDisint
public import NullSections.SliceFiber
public import NullSections.SliceSets
public import NullSections.Energy

/-!
# Slices of a measure on matrices

The slicing estimate of Hong, Liang and Shen in graph coordinates, for a family of measures.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

/-- A measure on a box of matrices with a ball bound has bounded mass. -/
theorem mass_le_mat (b C e : ℝ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ ω : Measure (M → κ → ℝ), ω (closedBall 0 b)ᶜ = 0 → Growth ω e C →
      ω univ ≤ ENNReal.ofReal C₁ := by
  obtain ⟨t, -, ht⟩ := (isCompact_closedBall (0 : M → κ → ℝ) b).finite_cover_balls
    (e := 1) one_pos
  obtain ⟨hfin, hcov⟩ := ht
  refine ⟨hfin.toFinset.card * |C| + 1, by positivity, fun ω hω hg ↦ ?_⟩
  have h1 : ω (closedBall 0 b) ≤ ∑ x ∈ hfin.toFinset, ω (closedBall x 1) := by
    refine (measure_mono (hcov.trans ?_)).trans (measure_biUnion_finset_le _ _)
    intro z hz
    simp only [mem_iUnion] at hz ⊢
    obtain ⟨x, hx, hzx⟩ := hz
    exact ⟨x, hfin.mem_toFinset.2 hx, ball_subset_closedBall hzx⟩
  have h2 : ∑ x ∈ hfin.toFinset, ω (closedBall x 1) ≤
      ENNReal.ofReal (hfin.toFinset.card * |C|) := by
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal |C|) fun x _ ↦ ?_).trans ?_
    · refine (hg x 1 one_pos le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.one_rpow, mul_one]; exact le_abs_self C
    · rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  calc ω univ ≤ ω (closedBall 0 b) + ω (closedBall 0 b)ᶜ := by
        rw [← union_compl_self (closedBall (0 : M → κ → ℝ) b)]; exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (hfin.toFinset.card * |C| + 1) := by
        rw [hω, add_zero]
        exact (h1.trans h2).trans (ENNReal.ofReal_le_ofReal (by linarith))

theorem slice {S : Type*} [MeasurableSpace S] (b C θ' θ : ℝ) (hb : 0 < b) (hC : 0 ≤ C)
    (h0 : 0 ≤ θ') (h1 : θ' < θ) (h2 : θ < dm I) (P : Measure S) [IsFiniteMeasure P]
    (ω : Kernel S (M → I ⊕ L → ℝ)) (hbox : ∀ s, ω s (closedBall 0 b)ᶜ = 0)
    (hgr : ∀ s, Growth (ω s) (dm M * dm (I ⊕ L) - θ') C) :
    ∃ (ωD : Kernel (S × (I ⊕ M → L → ℝ)) (M → I → ℝ))
      (G : ℕ → Set ((S × (I ⊕ M → L → ℝ)) × (M → I → ℝ))) (b' : ℝ),
      IsSFiniteKernel ωD ∧ (∀ N, MeasurableSet (G N)) ∧ Monotone G ∧
      (∀ p, ωD p (closedBall 0 b)ᶜ = 0) ∧ (∀ p, p.2 ∉ closedBall 0 b' → ωD p = 0) ∧
      (∀ f : S × (M → I ⊕ L → ℝ) × (I → L → ℝ) → ℝ≥0∞, Measurable f →
        ∫⁻ s, ∫⁻ A, (∫⁻ Q in closedBall 0 1, f (s, A, Q)) ∂(ω s) ∂P =
          ∫⁻ s, (∫⁻ D, ∫⁻ X, f (s, glue X D, fun i ↦ D (Sum.inl i)) ∂(ωD (s, D))) ∂P) ∧
      (∀ᵐ s ∂P, ∀ᵐ D, ωD (s, D) {X | ∀ N, ((s, D), X) ∉ G N} = 0) ∧
      (∀ N p X u, 0 < u → u ≤ 1 → ωD p ({X' | (p, X') ∈ G N} ∩ closedBall X u) ≤
        ENNReal.ofReal (N * u ^ (dm M * dm I - θ))) := by
  obtain ⟨C₀, hC₀, hmass⟩ := mass_le_mat (M := M) (κ := I ⊕ L) b C (dm M * dm (I ⊕ L) - θ')
  have hfin : ∀ s, IsFiniteMeasure (ω s) := fun s ↦
    ⟨(hmass _ (hbox s) (hgr s)).trans_lt ENNReal.ofReal_lt_top⟩
  have : IsFiniteKernel ω :=
    ⟨⟨ENNReal.ofReal C₀, ENNReal.ofReal_lt_top, fun s ↦ hmass _ (hbox s) (hgr s)⟩⟩
  obtain ⟨C₁, hC₁, hE⟩ := slice_energy (M := M) (L := L) b C θ' hb hC h0 (h1.trans h2)
  obtain ⟨ωD, b', hsf, hωf, hωb, hωb', hdis⟩ := slice_disint b hb ω hbox fun s ↦
    slice_ac b (C₁ * 1 ^ (dm M * dm I - θ')) (ω s) (hbox s) fun ε hε ↦
      hE (ω s) (hfin s) (hbox s) (hgr s) 1 ε one_pos le_rfl hε
  rcases isEmpty_or_nonempty M with hM | hM
  · have hm0 : dm M = 0 := by simp [dm]
    refine ⟨ωD, fun N ↦ {q | ωD q.1 univ ≤ N}, b', hsf, fun N ↦ ?_, fun N N' hN q hq ↦ ?_, hωb, hωb',
      fun f hf ↦ ?_, ae_of_all _ fun s ↦ ae_of_all _ fun D ↦ ?_, fun N p X u hu hu1 ↦ ?_⟩
    · exact measurableSet_le ((ωD.measurable_coe MeasurableSet.univ).comp measurable_fst)
        measurable_const
    · have hq' : ωD q.1 univ ≤ N := hq
      exact (hq'.trans (by exact_mod_cast hN) : ωD q.1 univ ≤ N')
    · exact lintegral_congr fun s ↦ hdis s (fun p ↦ f (s, p)) (hf.comp measurable_prodMk_left)
    · have := hωf (s, D)
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (measure_ne_top (ωD (s, D)) univ)
      have : {X : M → I → ℝ | ∀ N : ℕ, ((s, D), X) ∉ {q : (S × (I ⊕ M → L → ℝ)) × (M → I → ℝ) |
          ωD q.1 univ ≤ N}} = ∅ := by
        ext X
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_not]
        exact ⟨N, hN.le⟩
      rw [this, measure_empty]
    · rcases eq_empty_or_nonempty ({X' | (p, X') ∈ {q : (S × (I ⊕ M → L → ℝ)) × (M → I → ℝ) |
          ωD q.1 univ ≤ N}} ∩ closedBall X u) with he | ⟨X', hX', -⟩
      · rw [he, measure_empty]; exact bot_le
      · have hX2 : ωD p univ ≤ N := hX'
        refine (measure_mono (subset_univ _)).trans (hX2.trans ?_)
        rw [hm0, zero_mul, zero_sub, ← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (Nat.cast_nonneg _) ?_)
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu hu1 (by linarith)
  have hI : 1 ≤ dm M := by
    have : 1 ≤ Fintype.card M := Fintype.card_pos
    exact_mod_cast this
  have hdI : 0 < dm I := (h0.trans_lt h1).trans h2
  have he0 : 0 ≤ dm M * dm I - θ := by nlinarith
  obtain ⟨G, hGm, hGmono, hGball, hGae⟩ := slice_sets (dm M * dm I - θ) (dm M * dm I - θ') C₁ he0
    (by linarith) ωD hωf
  refine ⟨ωD, G, b', hsf, hGm, hGmono, hωb, hωb', fun f hf ↦ ?_, ae_of_all _ fun s ↦ ?_, hGball⟩
  · refine lintegral_congr fun s ↦ ?_
    exact hdis s (fun p ↦ f (s, p)) (hf.comp measurable_prodMk_left)
  · let ωs : Kernel (I ⊕ M → L → ℝ) (M → I → ℝ) :=
      ωD.comap (fun D ↦ (s, D)) measurable_prodMk_left
    have hωs : ∀ D, ωs D = ωD (s, D) := fun D ↦ Kernel.comap_apply _ _ _
    have hen : ∀ i : ℕ, ∫⁻ D, ∫⁻ X, ∫⁻ X',
        ENNReal.ofReal (Real.exp (-Real.pi * msq (X - X') / ((2 : ℝ)⁻¹ ^ i) ^ 2))
          ∂(ωs D) ∂(ωs D) ≤
        ENNReal.ofReal (C₁ * ((2 : ℝ)⁻¹ ^ i) ^ (dm M * dm I - θ')) := fun i ↦ by
      have hu : (0 : ℝ) < (2 : ℝ)⁻¹ ^ i := by positivity
      have hu1 : (2 : ℝ)⁻¹ ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      refine slice_fiber b _ _ hu (ω s) (hbox s) ωs (fun f hf ↦ ?_) fun ε hε ↦
        hE (ω s) (hfin s) (hbox s) (hgr s) _ ε hu hu1 hε
      simpa only [hωs] using hdis s f hf
    have hmeas : Measurable fun D : I ⊕ M → L → ℝ ↦ (s, D) := measurable_prodMk_left
    have hg := hGae ((volume : Measure (I ⊕ M → L → ℝ)).map fun D ↦ (s, D)) fun i ↦ by
      have hm : Measurable fun p : S × (I ⊕ M → L → ℝ) ↦ ∫⁻ X, ∫⁻ X',
          ENNReal.ofReal (Real.exp (-Real.pi * msq (X - X') / ((2 : ℝ)⁻¹ ^ i) ^ 2))
            ∂(ωD p) ∂(ωD p) := by
        have hc : Measurable fun q : (S × (I ⊕ M → L → ℝ)) × (M → I → ℝ) × (M → I → ℝ) ↦
            ENNReal.ofReal
              (Real.exp (-Real.pi * msq (q.2.1 - q.2.2) / ((2 : ℝ)⁻¹ ^ i) ^ 2)) := by
          unfold msq; fun_prop
        have h3 : Measurable fun q : (S × (I ⊕ M → L → ℝ)) × (M → I → ℝ) ↦ ∫⁻ X',
            ENNReal.ofReal (Real.exp (-Real.pi * msq (q.2 - X') / ((2 : ℝ)⁻¹ ^ i) ^ 2))
              ∂(ωD q.1) :=
          Measurable.lintegral_kernel_prod_right'
            (κ := ωD.comap (Prod.fst : (S × (I ⊕ M → L → ℝ)) × (M → I → ℝ) → _) measurable_fst)
            (f := fun q ↦ ENNReal.ofReal
              (Real.exp (-Real.pi * msq (q.1.2 - q.2) / ((2 : ℝ)⁻¹ ^ i) ^ 2)))
            (by unfold msq; fun_prop)
        exact Measurable.lintegral_kernel_prod_right' h3
      rw [lintegral_map hm hmeas]
      simpa only [hωs] using hen i
    exact ae_of_ae_map hmeas.aemeasurable hg

end NullSec
