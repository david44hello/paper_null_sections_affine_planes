-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.ExpTools

/-!
# Records of the masses

The samples are sorted by the sizes of their masses at finitely many scales. On each class the masses
have uniform bounds, so the estimate of the pairing applies.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

private theorem exists_level (c : ℕ → ℝ≥0∞) (q : ℝ≥0∞) (U : ℕ) (h1 : c (U + 1) ≤ q)
    (h2 : q ≤ c 0) : ∃ t : Fin (U + 1), c (t + 1) ≤ q ∧ q ≤ c t := by
  induction U with
  | zero => exact ⟨0, h1, h2⟩
  | succ U ih =>
    rcases le_total q (c (U + 1)) with h | h
    · exact ⟨Fin.last _, h1, h⟩
    · obtain ⟨t, ht1, ht2⟩ := ih h
      exact ⟨t.castSucc, ht1, ht2⟩

/-- The samples of `S` whose masses at the scales `i g`, `i ≤ K`, lie at the levels `r`. -/
def recSet {Y : Type*} (c : ℕ → ℝ≥0∞) (q p : ℕ → Y → ℝ≥0∞) (S : Set Y) (g : ℕ) {K U : ℕ}
    (r : Fin (K + 1) → Fin (U + 1) × Fin (U + 1)) : Set Y :=
  S ∩ ⋂ i : Fin (K + 1), {y | (c ((r i).1 + 1) ≤ q (i * g) y ∧ q (i * g) y ≤ c (r i).1) ∧
    (c ((r i).2 + 1) ≤ p (i * g) y ∧ p (i * g) y ≤ c (r i).2)}

theorem measurable_recSet {Y : Type*} [MeasurableSpace Y] (c : ℕ → ℝ≥0∞)
    (q p : ℕ → Y → ℝ≥0∞) (S : Set Y) (hS : MeasurableSet S) (hq : ∀ n, Measurable (q n))
    (hp : ∀ n, Measurable (p n)) (g : ℕ) {K U : ℕ}
    (r : Fin (K + 1) → Fin (U + 1) × Fin (U + 1)) : MeasurableSet (recSet c q p S g r) :=
  hS.inter (MeasurableSet.iInter fun i ↦
    ((measurableSet_le measurable_const (hq _)).inter (measurableSet_le (hq _) measurable_const)).inter
      ((measurableSet_le measurable_const (hp _)).inter (measurableSet_le (hp _) measurable_const)))

/-- Every sample has a record, or one of its masses is very small. -/
theorem cover_records {Y : Type*} [MeasurableSpace Y] (Γ : Measure Y) (c : ℕ → ℝ≥0∞)
    (q p : ℕ → Y → ℝ≥0∞) (S : Set Y) (g K U : ℕ) (hq : ∀ n y, q n y ≤ c 0) (hp : ∀ n y, p n y ≤ c 0)
    (X Z : ℝ≥0∞) (hX : ∀ i : Fin (K + 1), Γ {y | q (i * g) y < c (U + 1)} ≤ X)
    (hX' : ∀ i : Fin (K + 1), Γ {y | p (i * g) y < c (U + 1)} ≤ X) (E : Set Y)
    (hZ : ∀ r : Fin (K + 1) → Fin (U + 1) × Fin (U + 1), Γ (recSet c q p S g r ∩ E) ≤ Z) :
    Γ (S ∩ E) ≤ (K + 1) * X + (K + 1) * X +
      (Fintype.card (Fin (K + 1) → Fin (U + 1) × Fin (U + 1)) : ℝ≥0∞) * Z := by
  have hsub : S ∩ E ⊆ (⋃ i : Fin (K + 1), {y | q (i * g) y < c (U + 1)}) ∪
      (⋃ i : Fin (K + 1), {y | p (i * g) y < c (U + 1)}) ∪
        ⋃ r : Fin (K + 1) → Fin (U + 1) × Fin (U + 1), recSet c q p S g r ∩ E := by
    rintro y ⟨hyS, hyE⟩
    by_cases h1 : ∃ i : Fin (K + 1), q (i * g) y < c (U + 1)
    · exact Or.inl (Or.inl (mem_iUnion.2 h1))
    by_cases h2 : ∃ i : Fin (K + 1), p (i * g) y < c (U + 1)
    · exact Or.inl (Or.inr (mem_iUnion.2 h2))
    push Not at h1 h2
    choose a ha using fun i : Fin (K + 1) ↦ exists_level c (q (i * g) y) U (h1 i) (hq _ y)
    choose b hb using fun i : Fin (K + 1) ↦ exists_level c (p (i * g) y) U (h2 i) (hp _ y)
    exact Or.inr (mem_iUnion.2 ⟨fun i ↦ (a i, b i), ⟨hyS, mem_iInter.2 fun i ↦ ⟨ha i, hb i⟩⟩, hyE⟩)
  have hfin : ∀ (n : ℕ) (W : Fin n → Set Y) (V : ℝ≥0∞), (∀ i, Γ (W i) ≤ V) →
      Γ (⋃ i, W i) ≤ n * V := by
    intro n W V hW
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_card_nsmul _ _ V fun i _ ↦ hW i).trans
      (le_of_eq ?_))
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : Γ (⋃ r : Fin (K + 1) → Fin (U + 1) × Fin (U + 1), recSet c q p S g r ∩ E) ≤
      (Fintype.card (Fin (K + 1) → Fin (U + 1) × Fin (U + 1)) : ℝ≥0∞) * Z := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_card_nsmul _ _ Z fun r _ ↦ hZ r).trans
      (le_of_eq ?_))
    rw [Finset.card_univ, nsmul_eq_mul]
  have h4 := hfin (K + 1) _ X hX
  have h5 := hfin (K + 1) _ X hX'
  push_cast at h4 h5
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add h4 h5)) h3))

/-- The uniform bounds of the masses on one class. -/
theorem rec_product (c₀ ρ a b : ℝ) (hc₀ : 0 < c₀) (hρ : 0 < ρ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (g l t t' : ℕ) (hg : 0 < g) (q p : ℝ≥0∞) (h1 : ENNReal.ofReal (c₀ * ρ ^ (t + 1)) ≤ q)
    (h2 : ENNReal.ofReal (c₀ * ρ ^ (t' + 1)) ≤ p)
    (h : q * p ≤ ENNReal.ofReal (a * (2 : ℝ) ^ (-(b * (l / g * g : ℕ))))) :
    ENNReal.ofReal (c₀ * ρ ^ t) * ENNReal.ofReal (c₀ * ρ ^ t') ≤
      ENNReal.ofReal ((ρ⁻¹ ^ 2 * a * (2 : ℝ) ^ (b * g)) * (2 : ℝ) ^ (-(b * l))) := by
  have e1 : ∀ n : ℕ, c₀ * ρ ^ n = ρ⁻¹ * (c₀ * ρ ^ (n + 1)) := fun n ↦ by
    rw [pow_succ]; field_simp
  have h3 : (l : ℝ) ≤ (l / g * g : ℕ) + g := by
    have h4 := Nat.div_add_mod l g
    have h5 := Nat.mod_lt l hg
    have h6 : l ≤ l / g * g + g := by rw [mul_comm (l / g) g]; omega
    exact_mod_cast h6
  calc _ = ENNReal.ofReal (ρ⁻¹ ^ 2) * (ENNReal.ofReal (c₀ * ρ ^ (t + 1)) *
        ENNReal.ofReal (c₀ * ρ ^ (t' + 1))) := by
        rw [e1 t, e1 t', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (ρ⁻¹ ^ 2) * ENNReal.ofReal (a * (2 : ℝ) ^ (-(b * (l / g * g : ℕ)))) :=
        mul_le_mul_right ((mul_le_mul' h1 h2).trans h) _
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h7 : (2 : ℝ) ^ (-(b * (l / g * g : ℕ))) ≤ (2 : ℝ) ^ (b * g) * (2 : ℝ) ^ (-(b * l)) := by
          rw [← Real.rpow_add two_pos]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          nlinarith
        calc _ ≤ ρ⁻¹ ^ 2 * (a * ((2 : ℝ) ^ (b * g) * (2 : ℝ) ^ (-(b * l)))) := by gcongr
          _ = _ := by ring

private theorem measurableSet_cubeN (N : ℕ) (y : ι → ℝ) : MeasurableSet (cube N y) :=
  measurable_cellN N (measurableSet_singleton _)

private theorem cube_sub_of_mem (i n : ℕ) (x y : ι → ℝ) (hx : x ∈ cube (i + n) y) :
    cube (i + n) y ⊆ cube n x := by
  have h1 : cube (i + n) y = cube (i + n) x := by
    ext w
    have hx' : cell (i + n) x = cell (i + n) y := hx
    change cell (i + n) w = cell (i + n) y ↔ cell (i + n) w = cell (i + n) x
    rw [hx']
  rw [h1]
  exact cube_anti n i x

/-- The bounds for the cubes of one class at every scale. -/
theorem class_masses (ω : Measure (M → κ → ℝ)) [IsFiniteMeasure ω]
    (σ σ' : Kernel (M → κ → ℝ) (κ ⊕ M → ℝ)) [IsFiniteKernel σ] (hσ1 : ∀ A, σ A univ ≤ 1)
    (S : Set ((M → κ → ℝ) × (κ ⊕ M → ℝ))) (hσ' : ∀ A, σ' A = (σ A).restrict (Prod.mk A ⁻¹' S))
    (hS : MeasurableSet S) (n l : ℕ) (hnl : n ≤ l) (Q P : ℝ≥0∞)
    (hQ : ∀ q ∈ S, (ω.bind σ) (cube n q.2) ≤ Q)
    (hP : ∀ q ∈ S, ((σ q.1).map (PA q.1)) (cube n (PA q.1 q.2)) ≤ P) :
    (∀ y, (ω.bind σ') (cube l y) ≤ Q) ∧ ∀ A y, ((σ' A).map (PA A)) (cube l y) ≤ P := by
  have hle : ∀ A, σ' A ≤ σ A := fun A ↦ by rw [hσ']; exact Measure.restrict_le_self
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hnl
  refine ⟨fun y ↦ ?_, fun A y ↦ ?_⟩
  · by_cases h : ∃ q ∈ S, q.2 ∈ cube (i + n) y
    · obtain ⟨q, hq, hqy⟩ := h
      exact (bind_le ω σ σ' hle _).trans
        ((measure_mono (cube_sub_of_mem i n _ _ hqy)).trans (hQ q hq))
    · push Not at h
      have hcm := measurableSet_cubeN (i + n) y
      rw [Measure.bind_apply hcm σ'.measurable.aemeasurable]
      have h2 : ∀ A, σ' A (cube (i + n) y) = 0 := fun A ↦ by
        rw [hσ', Measure.restrict_apply hcm]
        have : cube (i + n) y ∩ Prod.mk A ⁻¹' S = ∅ := by
          ext x
          simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
          exact fun hx hxS ↦ h (A, x) hxS hx
        rw [this, measure_empty]
      simp only [h2, lintegral_zero]
      exact bot_le
  · have hPA := (continuous_PA A).measurable
    by_cases h : ∃ x, (A, x) ∈ S ∧ PA A x ∈ cube (i + n) y
    · obtain ⟨x, hx, hxy⟩ := h
      exact (Measure.map_mono (hle A) hPA _).trans
        ((measure_mono (cube_sub_of_mem i n _ _ hxy)).trans (hP (A, x) hx))
    · push Not at h
      have hcm := measurableSet_cubeN (i + n) y
      rw [Measure.map_apply hPA hcm, hσ', Measure.restrict_apply (hPA hcm)]
      have : PA A ⁻¹' cube (i + n) y ∩ Prod.mk A ⁻¹' S = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        exact fun hx hxS ↦ h x hxS hx
      rw [this, measure_empty]
      exact bot_le

/-- The samples with a very small mass at one scale. -/
theorem light_samples (b R : ℝ) (hb : 0 < b) : ∃ C₄ : ℝ, 0 < C₄ ∧
    ∀ ω : Measure (M → κ → ℝ), IsFiniteMeasure ω → ω (closedBall 0 b)ᶜ = 0 →
    ∀ σ : Kernel (M → κ → ℝ) (κ ⊕ M → ℝ), IsFiniteKernel σ → (∀ A, σ A univ ≤ 1) →
      (∀ A, σ A (closedBall 0 R)ᶜ = 0) → ∀ (n : ℕ) (τ : ℝ≥0∞),
      (ω ⊗ₘ σ) {q | (ω.bind σ) (cube n q.2) < τ} ≤
        ENNReal.ofReal (C₄ * 2 ^ (n * dm (κ ⊕ M))) * τ ∧
      (ω ⊗ₘ σ) {q | ((σ q.1).map (PA q.1)) (cube n (PA q.1 q.2)) < τ} ≤
        ENNReal.ofReal (C₄ * 2 ^ (n * dm (κ ⊕ M))) * τ * ω univ := by
  obtain ⟨C, hC, h1⟩ := light_cubes (ι := κ ⊕ M) R
  obtain ⟨C', hC', h2⟩ := light_cubes (ι := M) ((1 + dm κ * b) * |R|)
  refine ⟨C + C', by positivity, fun ω hω hbox σ hσ hσ1 hσR n τ ↦ ⟨?_, ?_⟩⟩
  · have hμu : (ω.bind σ) univ ≤ ω univ := bind_univ_le ω σ hσ1
    have hμf : IsFiniteMeasure (ω.bind σ) := ⟨hμu.trans_lt (measure_lt_top _ _)⟩
    have hμR : (ω.bind σ) (closedBall 0 R)ᶜ = 0 := by
      rw [Measure.bind_apply isClosed_closedBall.measurableSet.compl σ.measurable.aemeasurable]
      simp [hσR]
    have hE : MeasurableSet {x : κ ⊕ M → ℝ | (ω.bind σ) (cube n x) < τ} :=
      measurableSet_lt (measurable_cubeMass _ n) measurable_const
    have h3 : (ω ⊗ₘ σ) {q | (ω.bind σ) (cube n q.2) < τ} =
        (ω.bind σ) {x | (ω.bind σ) (cube n x) < τ} := by
      have hE' : MeasurableSet {q : (M → κ → ℝ) × (κ ⊕ M → ℝ) | (ω.bind σ) (cube n q.2) < τ} :=
        measurable_snd hE
      rw [Measure.bind_apply hE σ.measurable.aemeasurable, Measure.compProd_apply hE']
      rfl
    rw [h3]
    refine ((h1 (ω.bind σ) (ω.bind σ) hμf le_rfl n τ).2 hμR).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    gcongr; linarith
  · have hE : MeasurableSet {q : (M → κ → ℝ) × (κ ⊕ M → ℝ) |
        ((σ q.1).map (PA q.1)) (cube n (PA q.1 q.2)) < τ} :=
      measurableSet_lt (measurable_projMass σ n) measurable_const
    rw [Measure.compProd_apply hE, ← lintegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hbox] with A hA
    have hA' : A ∈ closedBall (0 : M → κ → ℝ) b := not_not.1 hA
    have hPA := (continuous_PA A).measurable
    have hk : 0 ≤ dm κ := Nat.cast_nonneg _
    have hnorm : ∀ x : κ ⊕ M → ℝ, ‖PA A x‖ ≤ (1 + dm κ * b) * ‖x‖ := fun x ↦ by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a ↦ ?_
      have h4 : ∀ i, |A a i| ≤ b := fun i ↦ by
        rw [mem_closedBall_zero_iff] at hA'
        exact ((norm_le_pi_norm (A a) i).trans (norm_le_pi_norm A a)).trans hA'
      have h5 : |∑ i, A a i * x (Sum.inl i)| ≤ dm κ * (b * ‖x‖) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have h6 : ∀ i ∈ Finset.univ, |A a i * x (Sum.inl i)| ≤ b * ‖x‖ := fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (h4 i) (norm_le_pi_norm x (Sum.inl i)) (abs_nonneg _) hb.le
        simpa [dm] using Finset.sum_le_card_nsmul Finset.univ _ _ h6
      have h7 : |x (Sum.inr a)| ≤ ‖x‖ := norm_le_pi_norm x (Sum.inr a)
      rw [Real.norm_eq_abs]
      calc |PA A x a| ≤ |x (Sum.inr a)| + |∑ i, A a i * x (Sum.inl i)| := abs_sub _ _
        _ ≤ _ := by linarith
    have hνR : ((σ A).map (PA A)) (closedBall 0 ((1 + dm κ * b) * |R|))ᶜ = 0 := by
      rw [Measure.map_apply hPA isClosed_closedBall.measurableSet.compl, preimage_compl]
      refine measure_mono_null (compl_subset_compl.2 fun x hx ↦ ?_) (hσR A)
      rw [mem_closedBall_zero_iff] at hx
      rw [mem_preimage, mem_closedBall_zero_iff]
      refine (hnorm x).trans ?_
      gcongr
      exact hx.trans (le_abs_self R)
    have hEy : MeasurableSet {y : M → ℝ | ((σ A).map (PA A)) (cube n y) < τ} :=
      measurableSet_lt (measurable_cubeMass _ n) measurable_const
    have h8 := (h2 ((σ A).map (PA A)) ((σ A).map (PA A)) inferInstance le_rfl n τ).2 hνR
    rw [Measure.map_apply hPA hEy] at h8
    refine h8.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have h9 : dm M ≤ dm (κ ⊕ M) := by simp [dm]
    have h10 : (2 : ℝ) ^ (n * dm M) ≤ 2 ^ (n * dm (κ ⊕ M)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by gcongr)
    calc C' * (2 : ℝ) ^ (n * dm M) ≤ C' * 2 ^ (n * dm (κ ⊕ M)) := by gcongr
      _ ≤ _ := by gcongr; linarith

end NullSec
