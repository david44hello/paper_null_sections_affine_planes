-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Bands
public import NullSections.Pair

/-!
# The lower bound for the pairing

Products of cubes, and ratios of masses.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

private theorem measurable_cell' (N : ℕ) : Measurable (cell N : (ι → ℝ) → ι → ℤ) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  exact Int.measurable_floor.comp ((measurable_pi_apply i).const_mul _)

private theorem measurable_mass (μ : Measure (ι → ℝ)) (N : ℕ) :
    Measurable fun x ↦ μ (cube N x) :=
  (Measurable.of_discrete (f := fun q : ι → ℤ ↦ μ {w | cell N w = q})).comp (measurable_cell' N)

private theorem cell_close {N : ℕ} {z x : ι → ℝ} (h : cell N z = cell N x) (i : ι) :
    (2 : ℝ) ^ N * |z i - x i| ≤ 1 := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun h i)
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ N)] at h1
  exact h1.le

/-- The Gaussian kernel is bounded below on a product of two cubes. -/
private theorem gauss_lower (b : ℝ) (hb : 0 < b) {A : M → κ → ℝ}
    (hA : A ∈ closedBall (0 : M → κ → ℝ) b) (N : ℕ) {x z x' : κ ⊕ M → ℝ}
    (hz : cell N z = cell N x) (hx' : cell N (PA A x') = cell N (PA A x)) :
    1 ≤ ENNReal.ofReal (Real.exp (Real.pi * (dm M * (2 + dm κ * b) ^ 2))) *
      ENNReal.ofReal (Real.exp (-Real.pi * ((4 : ℝ) ^ N * nsq (PA A (x' - z))))) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
  have hAb : ∀ a i, |A a i| ≤ b := fun a i ↦ by
    rw [mem_closedBall_zero_iff] at hA
    exact ((norm_le_pi_norm (A a) i).trans (norm_le_pi_norm A a)).trans hA
  have ht : (0 : ℝ) < 2 ^ N := by positivity
  have h1 : ∀ a, (4 : ℝ) ^ N * PA A (x' - z) a ^ 2 ≤ (2 + dm κ * b) ^ 2 := by
    intro a
    have h2 : (2 : ℝ) ^ N * |PA A (z - x) a| ≤ 1 + dm κ * b := by
      have h3 : |PA A (z - x) a| ≤ |z (Sum.inr a) - x (Sum.inr a)| +
          ∑ i, |A a i * (z (Sum.inl i) - x (Sum.inl i))| :=
        (abs_sub _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      have h4 : (2 : ℝ) ^ N * ∑ i, |A a i * (z (Sum.inl i) - x (Sum.inl i))| ≤ dm κ * b := by
        rw [Finset.mul_sum]
        have h5 : ∀ i ∈ Finset.univ,
            (2 : ℝ) ^ N * |A a i * (z (Sum.inl i) - x (Sum.inl i))| ≤ b := fun i _ ↦ by
          rw [abs_mul, mul_left_comm]
          calc |A a i| * ((2 : ℝ) ^ N * |z (Sum.inl i) - x (Sum.inl i)|) ≤ b * 1 :=
                mul_le_mul (hAb a i) (cell_close hz _) (by positivity) hb.le
            _ = b := mul_one b
        simpa [dm] using Finset.sum_le_card_nsmul Finset.univ _ _ h5
      calc (2 : ℝ) ^ N * |PA A (z - x) a| ≤ 2 ^ N * (|z (Sum.inr a) - x (Sum.inr a)| +
            ∑ i, |A a i * (z (Sum.inl i) - x (Sum.inl i))|) := by gcongr
        _ ≤ 1 + dm κ * b := by rw [mul_add]; exact add_le_add (cell_close hz _) h4
    have h6 : (2 : ℝ) ^ N * |PA A x' a - PA A x a| ≤ 1 := cell_close hx' a
    have h7 : PA A (x' - z) a = (PA A x' a - PA A x a) - PA A (z - x) a := by
      rw [PA_sub, PA_sub]
      simp only [Pi.sub_apply]
      ring
    have h8 : (2 : ℝ) ^ N * |PA A (x' - z) a| ≤ 2 + dm κ * b := by
      rw [h7]
      calc (2 : ℝ) ^ N * |PA A x' a - PA A x a - PA A (z - x) a| ≤
            2 ^ N * (|PA A x' a - PA A x a| + |PA A (z - x) a|) := by gcongr; exact abs_sub _ _
        _ ≤ 2 + dm κ * b := by rw [mul_add]; linarith
    have h9 : (4 : ℝ) ^ N * PA A (x' - z) a ^ 2 = (2 ^ N * |PA A (x' - z) a|) ^ 2 := by
      rw [mul_pow, sq_abs, ← pow_mul, mul_comm N 2, pow_mul]
      norm_num
    rw [h9]
    exact pow_le_pow_left₀ (by positivity) h8 2
  have h10 : (4 : ℝ) ^ N * nsq (PA A (x' - z)) ≤ dm M * (2 + dm κ * b) ^ 2 := by
    rw [nsq, Finset.mul_sum]
    simpa [dm] using Finset.sum_le_card_nsmul Finset.univ _ _ fun a _ ↦ h1 a
  nlinarith [Real.pi_pos]

theorem pair_lower (b : ℝ) (hb : 0 < b) : ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ A ∈ closedBall (0 : M → κ → ℝ) b,
    ∀ (σ₀ σ₁ ρ : Measure (κ ⊕ M → ℝ)), IsFiniteMeasure σ₀ → IsFiniteMeasure ρ → σ₁ ≤ σ₀ →
    ∀ N : ℕ, ∫⁻ x, ρ (cube N x) * (σ₁.map (PA A)) (cube N (PA A x)) / σ₀ (cube N x) ∂σ₁ ≤
      ENNReal.ofReal (C₃ * 2 ^ (-(N * dm M))) * pair N A σ₁ ρ := by
  set C : ℝ := Real.exp (Real.pi * (dm M * (2 + dm κ * b) ^ 2)) with hC
  refine ⟨C, Real.exp_pos _, fun A hA σ₀ σ₁ ρ hσ₀ hρ hle N ↦ ?_⟩
  have hσ₁ : IsFiniteMeasure σ₁ := isFiniteMeasure_of_le σ₀ hle
  let G : (κ ⊕ M → ℝ) → (κ ⊕ M → ℝ) → ℝ≥0∞ := fun z x' ↦
    ENNReal.ofReal (Real.exp (-Real.pi * ((4 : ℝ) ^ N * nsq (PA A (x' - z)))))
  have hG : Measurable (Function.uncurry G) := by
    have h1 : Continuous fun p : (κ ⊕ M → ℝ) × (κ ⊕ M → ℝ) ↦
        Real.exp (-Real.pi * ((4 : ℝ) ^ N * nsq (PA A (p.2 - p.1)))) := by
      have h2 := (continuous_PA A).comp
        (continuous_snd.sub continuous_fst : Continuous fun p :
          (κ ⊕ M → ℝ) × (κ ⊕ M → ℝ) ↦ p.2 - p.1)
      unfold nsq
      exact Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul
        (continuous_finsetSum _ fun a _ ↦ ((continuous_apply a).comp h2).pow 2)))
    exact ENNReal.measurable_ofReal.comp h1.measurable
  have hG1 : ∀ z, Measurable (G z) := fun z ↦ hG.of_uncurry_left
  have hG2 : ∀ x, Measurable fun z ↦ G z x := fun x ↦ hG.of_uncurry_right
  let g : (κ ⊕ M → ℝ) → ℝ≥0∞ := fun z ↦ ∫⁻ x', G z x' ∂σ₁
  have hg : Measurable g := hG.lintegral_prod_right'
  -- the mass of the cube of the projection is controlled by the Gaussian integral
  have hmass : ∀ x z, cell N z = cell N x →
      (σ₁.map (PA A)) (cube N (PA A x)) ≤ ENNReal.ofReal C * g z := by
    intro x z hz
    have hm : MeasurableSet (cube N (PA A x) : Set (M → ℝ)) :=
      measurable_cell' N (measurableSet_singleton _)
    change _ ≤ ENNReal.ofReal C * ∫⁻ x', G z x' ∂σ₁
    rw [Measure.map_apply (continuous_PA A).measurable hm, ← setLIntegral_one,
      ← lintegral_const_mul _ (hG1 z)]
    refine (setLIntegral_mono' ((continuous_PA A).measurable hm) fun x' hx' ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    exact gauss_lower b hb hA N hz hx'
  let D : Set ((κ ⊕ M → ℝ) × (κ ⊕ M → ℝ)) := {p | cell N p.2 = cell N p.1}
  have hD : MeasurableSet D := measurableSet_eq_fun
    ((measurable_cell' N).comp measurable_snd) ((measurable_cell' N).comp measurable_fst)
  let k : (κ ⊕ M → ℝ) × (κ ⊕ M → ℝ) → ℝ≥0∞ :=
    D.indicator fun p ↦ g p.2 * (σ₀ (cube N p.1))⁻¹
  have hk : Measurable k := ((hg.comp measurable_snd).mul
    ((measurable_mass σ₀ N).comp measurable_fst).inv).indicator hD
  have hstep1 : ∀ x, ρ (cube N x) * (σ₁.map (PA A)) (cube N (PA A x)) / σ₀ (cube N x) ≤
      ENNReal.ofReal C * ∫⁻ z, k (x, z) ∂ρ := by
    intro x
    have hQ : MeasurableSet (cube N x : Set (κ ⊕ M → ℝ)) :=
      measurable_cell' N (measurableSet_singleton _)
    have h1 : ρ (cube N x) * (σ₁.map (PA A)) (cube N (PA A x)) ≤
        ENNReal.ofReal C * ∫⁻ z in cube N x, g z ∂ρ := by
      rw [← lintegral_const_mul _ hg, mul_comm, ← setLIntegral_const]
      exact setLIntegral_mono' hQ fun z hz ↦ hmass x z hz
    have h2 : ∫⁻ z, k (x, z) ∂ρ = (∫⁻ z in cube N x, g z ∂ρ) * (σ₀ (cube N x))⁻¹ := by
      rw [← lintegral_mul_const _ hg, ← lintegral_indicator hQ]
      rfl
    rw [h2, ← mul_assoc, div_eq_mul_inv]
    gcongr
  have hstep2 : ∀ z, ∫⁻ x, k (x, z) ∂σ₁ ≤ g z := by
    intro z
    have hQ : MeasurableSet (cube N z : Set (κ ⊕ M → ℝ)) :=
      measurable_cell' N (measurableSet_singleton _)
    have h1 : ∀ x, k (x, z) = (cube N z).indicator (fun _ ↦ g z * (σ₀ (cube N z))⁻¹) x := by
      intro x
      by_cases hx : cell N z = cell N x
      · have h2 : cube N x = cube N z := by
          ext w
          change cell N w = cell N x ↔ cell N w = cell N z
          rw [hx]
        rw [indicator_of_mem (show x ∈ cube N z from hx.symm), ← h2]
        exact indicator_of_mem (show (x, z) ∈ D from hx) _
      · rw [indicator_of_notMem (show x ∉ cube N z from fun h ↦ hx h.symm)]
        exact indicator_of_notMem (show (x, z) ∉ D from hx) _
    rw [lintegral_congr h1, lintegral_indicator hQ, setLIntegral_const, mul_assoc]
    refine (mul_le_mul_right ?_ (g z)).trans (mul_one _).le
    rw [mul_comm, ← div_eq_mul_inv]
    exact (ENNReal.div_le_div_right (hle _) _).trans ENNReal.div_self_le_one
  have hpair : pair N A σ₁ ρ = ENNReal.ofReal ((2 : ℝ) ^ (N * dm M)) * ∫⁻ z, g z ∂ρ := by
    have h1 : ∫⁻ z, g z ∂ρ = ∫⁻ x, ∫⁻ z, G z x ∂ρ ∂σ₁ :=
      lintegral_lintegral_swap hG.aemeasurable
    have h2 : Measurable fun x ↦ ∫⁻ z, G z x ∂ρ := hG.lintegral_prod_left'
    rw [h1, ← lintegral_const_mul _ h2]
    refine lintegral_congr fun x ↦ ?_
    rw [← lintegral_const_mul _ (hG2 x)]
    exact lintegral_congr fun z ↦ ENNReal.ofReal_mul (by positivity)
  calc ∫⁻ x, ρ (cube N x) * (σ₁.map (PA A)) (cube N (PA A x)) / σ₀ (cube N x) ∂σ₁
      ≤ ∫⁻ x, ENNReal.ofReal C * ∫⁻ z, k (x, z) ∂ρ ∂σ₁ := lintegral_mono hstep1
    _ = ENNReal.ofReal C * ∫⁻ z, ∫⁻ x, k (x, z) ∂σ₁ ∂ρ := by
        rw [lintegral_const_mul _ hk.lintegral_prod_right']
        congr 1
        exact lintegral_lintegral_swap (f := fun x z ↦ k (x, z)) hk.aemeasurable
    _ ≤ ENNReal.ofReal C * ∫⁻ z, g z ∂ρ := by gcongr; exact hstep2 _
    _ = ENNReal.ofReal (C * 2 ^ (-(N * dm M))) * pair N A σ₁ ρ := by
        rw [hpair, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
          ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, mul_one]

private theorem cell_preimage (N : ℕ) (T : Set (ι → ℤ)) (μ : Measure (ι → ℝ)) :
    μ (cell N ⁻¹' T) = ∑' q : T, μ (cell N ⁻¹' {(q : ι → ℤ)}) :=
  (tsum_measure_preimage_singleton (to_countable T) fun q _ ↦
    measurable_cell' N (measurableSet_singleton q)).symm

/-- The cubes that meet a ball. -/
private theorem card_cells (R : ℝ) (N : ℕ) : ∃ F : Finset (ι → ℤ),
    (∀ x ∈ closedBall (0 : ι → ℝ) R, cell N x ∈ F) ∧
      (F.card : ℝ) ≤ (3 * (⌈|R|⌉₊ + 1)) ^ Fintype.card ι * 2 ^ (N * dm ι) := by
  classical
  set n : ℕ := (⌈|R|⌉₊ + 1) * 2 ^ N with hn
  refine ⟨Fintype.piFinset fun _ ↦ Finset.Icc (-(n : ℤ)) n, fun x hx ↦ ?_, ?_⟩
  · refine Fintype.mem_piFinset.2 fun i ↦ Finset.mem_Icc.2 ?_
    rw [mem_closedBall_zero_iff] at hx
    have h1 : |x i| ≤ ⌈|R|⌉₊ + 1 :=
      ((norm_le_pi_norm x i).trans hx).trans
        ((le_abs_self R).trans ((Nat.le_ceil |R|).trans (by linarith)))
    have h2 : |(2 : ℝ) ^ N * x i| ≤ n := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ N), hn]
      push_cast
      rw [mul_comm]
      gcongr
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    refine ⟨Int.le_floor.2 (by push_cast; exact h3), ?_⟩
    have h5 : ((⌊(2 : ℝ) ^ N * x i⌋ : ℤ) : ℝ) ≤ ((n : ℤ) : ℝ) :=
      (Int.floor_le _).trans (by push_cast; exact h4)
    change ⌊(2 : ℝ) ^ N * x i⌋ ≤ (n : ℤ)
    exact Int.cast_le.1 h5
  · have h1 : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by
      rw [Int.card_Icc]; omega
    rw [Fintype.card_piFinset, Finset.prod_const, h1, Finset.card_univ]
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h2 : (2 : ℝ) ^ (N * dm ι) = ((2 : ℝ) ^ N) ^ Fintype.card ι := by
      rw [Real.rpow_mul two_pos.le, Real.rpow_natCast, Real.rpow_natCast]
    rw [h2, ← mul_pow]
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h3 : ((n : ℕ) : ℝ) = (⌈|R|⌉₊ + 1) * 2 ^ N := by rw [hn]; push_cast; ring
    have h4 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    calc 2 * (n : ℝ) + 1 ≤ 3 * n := by linarith
      _ = _ := by rw [h3]; ring

theorem light_cubes (R : ℝ) : ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ (ν ν' : Measure (ι → ℝ)), IsFiniteMeasure ν →
    ν' ≤ ν → ∀ (N : ℕ) (τ : ℝ≥0∞),
      ν' {x | ν' (cube N x) < τ * ν (cube N x)} ≤ τ * ν univ ∧
      (ν (closedBall 0 R)ᶜ = 0 → ν {x | ν (cube N x) < τ} ≤
        ENNReal.ofReal (C₄ * 2 ^ (N * dm ι)) * τ) := by
  classical
  refine ⟨(3 * (⌈|R|⌉₊ + 1)) ^ Fintype.card ι, by positivity, fun ν ν' _ hle N τ ↦ ⟨?_, ?_⟩⟩
  · let T : Set (ι → ℤ) := {q | ν' (cell N ⁻¹' {q}) < τ * ν (cell N ⁻¹' {q})}
    change ν' (cell N ⁻¹' T) ≤ _
    calc ν' (cell N ⁻¹' T) = ∑' q : T, ν' (cell N ⁻¹' {(q : ι → ℤ)}) := cell_preimage N T ν'
      _ ≤ ∑' q : T, τ * ν (cell N ⁻¹' {(q : ι → ℤ)}) := ENNReal.tsum_le_tsum fun q ↦ q.2.le
      _ = τ * ν (cell N ⁻¹' T) := by rw [ENNReal.tsum_mul_left, ← cell_preimage]
      _ ≤ τ * ν univ := by gcongr; exact subset_univ _
  · intro hR
    obtain ⟨F, hF, hcard⟩ := card_cells (ι := ι) R N
    let F' := F.filter fun q ↦ ν (cell N ⁻¹' {q}) < τ
    have hsub : {x | ν (cube N x) < τ} ⊆ (⋃ q ∈ F', cell N ⁻¹' {q}) ∪ (closedBall 0 R)ᶜ := by
      intro x hx
      by_cases hxR : x ∈ closedBall (0 : ι → ℝ) R
      · refine Or.inl (mem_iUnion₂.2 ⟨cell N x, Finset.mem_filter.2 ⟨hF x hxR, hx⟩, rfl⟩)
      · exact Or.inr hxR
    calc ν {x | ν (cube N x) < τ} ≤ ν (⋃ q ∈ F', cell N ⁻¹' {q}) + ν (closedBall 0 R)ᶜ :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = ν (⋃ q ∈ F', cell N ⁻¹' {q}) := by rw [hR, add_zero]
      _ ≤ ∑ q ∈ F', ν (cell N ⁻¹' {q}) := measure_biUnion_finset_le _ _
      _ ≤ F'.card • τ := Finset.sum_le_card_nsmul _ _ _ fun q hq ↦ (Finset.mem_filter.1 hq).2.le
      _ ≤ _ := by
          rw [nsmul_eq_mul]
          gcongr
          rw [← ENNReal.ofReal_natCast]
          refine ENNReal.ofReal_le_ofReal (le_trans ?_ hcard)
          exact_mod_cast Finset.card_filter_le _ _

end NullSec
