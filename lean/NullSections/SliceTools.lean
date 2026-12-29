-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.SliceDefs
public import NullSections.Dual

/-!
# Tools for slicing

Matrices as vectors, integrals over the rows of a matrix, and energies of images of measures.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

/-- The entries of a matrix as one vector. -/
def unc (X : M → L → ℝ) : M × L → ℝ := fun p ↦ X p.1 p.2

theorem continuous_unc : Continuous (unc : (M → L → ℝ) → _) := by unfold unc; fun_prop

theorem msq_eq_nsq (X : M → L → ℝ) : msq X = nsq (unc X) := by
  simp only [msq, nsq, unc, Fintype.sum_prod_type]

theorem unc_sub (X Y : M → L → ℝ) : unc (X - Y) = unc X - unc Y := rfl

theorem dm_prod : dm (M × L) = dm M * dm L := by simp [dm]

/-- Volume is preserved. -/
theorem mp_unc : MeasurePreserving (unc : (M → L → ℝ) → M × L → ℝ) := by
  refine ⟨continuous_unc.measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply continuous_unc.measurable (MeasurableSet.univ_pi hs)]
  have h1 : unc ⁻¹' (pi univ s) = pi univ fun a : M ↦ pi univ fun l : L ↦ s (a, l) := by
    ext X
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, unc, Prod.forall]
  rw [h1, volume_pi, Measure.pi_pi, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun a _ ↦ by rw [volume_pi, Measure.pi_pi]

/-- An integral over matrices whose rows come in two groups. -/
theorem lintegral_rows (F : (I ⊕ M → L → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ D, F D = ∫⁻ Q : I → L → ℝ, ∫⁻ B : M → L → ℝ, F (Sum.elim Q B) := by
  have h := (volume_measurePreserving_sumPiEquivProdPi_symm fun _ : I ⊕ M ↦ L → ℝ).lintegral_comp hF
  rw [← h, Measure.volume_eq_prod, lintegral_prod
    (fun a ↦ F ((MeasurableEquiv.sumPiEquivProdPi fun _ : I ⊕ M ↦ L → ℝ).symm a))
    (hF.comp (MeasurableEquiv.measurable _)).aemeasurable]
  exact lintegral_congr fun a ↦ lintegral_congr fun b ↦ congrArg F (by funext i; cases i <;> rfl)

theorem measurable_rows : Measurable fun p : (I → L → ℝ) × (M → L → ℝ) ↦
    (Sum.elim p.1 p.2 : I ⊕ M → L → ℝ) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  cases i with
  | inl i => exact (measurable_pi_apply i).comp measurable_fst
  | inr a => exact (measurable_pi_apply a).comp measurable_snd

theorem ft_map' {X : Type*} [MeasurableSpace X] (ω : Measure X) (g : X → ι → ℝ) (hg : Measurable g)
    (ξ : ι → ℝ) : ft (ω.map g) ξ =
      ∫ x, Complex.exp (((-(2 * Real.pi * ∑ i, g x i * ξ i) : ℝ) : ℂ) * Complex.I) ∂ω := by
  have hc : Continuous fun y : ι → ℝ ↦
      Complex.exp (((-(2 * Real.pi * ∑ i, y i * ξ i) : ℝ) : ℂ) * Complex.I) := by fun_prop
  exact integral_map hg.aemeasurable hc.aestronglyMeasurable

/-- The transform of an image, with a weight, depends continuously on parameters. -/
theorem continuous_ft_family {T X : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (ω : Measure X) [IsFiniteMeasure ω] (w : T → X → ℝ)
    (hw : Continuous fun p : T × X ↦ w p.1 p.2) (hw1 : ∀ t x, |w t x| ≤ 1)
    (g : T → X → ι → ℝ) (hg : Continuous fun p : T × X ↦ g p.1 p.2) :
    Continuous fun p : T × (ι → ℝ) ↦ ∫ x, (w p.1 x : ℂ) *
      Complex.exp (((-(2 * Real.pi * ∑ i, g p.1 x i * p.2 i) : ℝ) : ℂ) * Complex.I) ∂ω := by
  have hc : Continuous fun q : (T × (ι → ℝ)) × X ↦ (w q.1.1 q.2 : ℂ) *
      Complex.exp (((-(2 * Real.pi * ∑ i, g q.1.1 q.2 i * q.1.2 i) : ℝ) : ℂ) * Complex.I) := by
    have h1 : Continuous fun q : (T × (ι → ℝ)) × X ↦ w q.1.1 q.2 :=
      hw.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have h2 : Continuous fun q : (T × (ι → ℝ)) × X ↦ g q.1.1 q.2 :=
      hg.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have h3 : Continuous fun q : (T × (ι → ℝ)) × X ↦ ∑ i, g q.1.1 q.2 i * q.1.2 i :=
      continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp h2).mul
        ((continuous_apply i).comp (continuous_snd.comp continuous_fst))
    exact (Complex.continuous_ofReal.comp h1).mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul h3).neg).mul continuous_const))
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun p ↦ (hc.comp (Continuous.prodMk_right p)).aestronglyMeasurable)
    (fun p ↦ ae_of_all _ fun x ↦ ?_) (integrable_const _)
    (ae_of_all _ fun x ↦ hc.comp (Continuous.prodMk_left x))
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
  exact hw1 _ _

/-- The energy of an image with a Gaussian weight. -/
theorem energy_map {X : Type*} [MeasurableSpace X] (ω : Measure X) [IsFiniteMeasure ω]
    (g : X → ι → ℝ) (hg : Measurable g) (t : ℝ) (ht : 0 < t) :
    ∫⁻ ξ, ‖ft (ω.map g) ξ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, (t * ξ i) ^ 2)) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (t ^ (-dm ι) *
        Real.exp (-Real.pi * nsq (g x - g y) / t ^ 2)) ∂ω ∂ω := by
  have e1 : ∏ _i : ι, t⁻¹ = t ^ (-dm ι) := by
    rw [Finset.prod_const, Finset.card_univ, Real.rpow_neg ht.le, Real.rpow_natCast, inv_pow]
  have hm : Measurable fun p : (ι → ℝ) × (ι → ℝ) ↦
      ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, ((p.1 i - p.2 i) / t) ^ 2)) := by fun_prop
  have hm1 : ∀ x : ι → ℝ, Measurable fun y : ι → ℝ ↦
      ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, ((x i - y i) / t) ^ 2)) := fun x ↦ by fun_prop
  have hin : ∀ x : ι → ℝ, ∫⁻ y, ENNReal.ofReal
      (Real.exp (-Real.pi * ∑ i, ((x i - y i) / t) ^ 2)) ∂(ω.map g) =
      ∫⁻ y, ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, ((x i - g y i) / t) ^ 2)) ∂ω := fun x ↦
    lintegral_map (hm1 x) hg
  have hm2 : Measurable fun x : ι → ℝ ↦ ∫⁻ y, ENNReal.ofReal
      (Real.exp (-Real.pi * ∑ i, ((x i - y i) / t) ^ 2)) ∂(ω.map g) := hm.lintegral_prod_right'
  rw [lintegral_ft_gauss _ (fun _ ↦ t) fun _ ↦ ht, e1, lintegral_map hm2 hg,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x ↦ ?_
  rw [hin, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 3
  simp only [nsq, Pi.sub_apply, div_pow, ← Finset.sum_div]
  ring

/-- A bound for all Gaussian weights is a bound without weight. -/
theorem energy_sup {T : Type*} [MeasurableSpace T] (μ : Measure T) [SFinite μ]
    (E : T → (ι → ℝ) → ℝ≥0∞) (hE : Measurable (Function.uncurry E)) (B : ℝ≥0∞)
    (h : ∀ ε : ℝ, 0 < ε → ∫⁻ t, (∫⁻ ξ, E t ξ *
      ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, (ε * ξ i) ^ 2))) ∂μ ≤ B) :
    ∫⁻ t, (∫⁻ ξ, E t ξ) ∂μ ≤ B := by
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n ↦ by positivity
  let G : ℕ → T × (ι → ℝ) → ℝ≥0∞ := fun n p ↦ E p.1 p.2 *
    ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, (ε n * p.2 i) ^ 2))
  have hG : ∀ n, Measurable (G n) := fun n ↦ hE.mul (by fun_prop)
  have hlim : ∀ p, Tendsto (fun n ↦ G n p) atTop (𝓝 (E p.1 p.2)) := by
    intro p
    have h1 : Tendsto (fun n ↦ -Real.pi * ∑ i, (ε n * p.2 i) ^ 2) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n ↦ -Real.pi * ∑ i, (ε n * p.2 i) ^ 2) atTop
          (𝓝 (-Real.pi * ∑ i, ((0 : ℝ) * p.2 i) ^ 2)) :=
        (tendsto_finsetSum _ fun i _ ↦
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (p.2 i)).pow 2).const_mul _
      simpa using h2
    have h3 : Tendsto (fun n ↦ ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, (ε n * p.2 i) ^ 2))) atTop
        (𝓝 1) := by
      have h4 := ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto 0).comp h1)
      rw [Real.exp_zero, ENNReal.ofReal_one] at h4
      exact h4
    have h5 := ENNReal.Tendsto.const_mul (a := E p.1 p.2) h3 (Or.inl one_ne_zero)
    rwa [mul_one] at h5
  rw [← lintegral_prod (fun p : T × (ι → ℝ) ↦ E p.1 p.2) hE.aemeasurable]
  calc ∫⁻ p, E p.1 p.2 ∂(μ.prod volume) = ∫⁻ p, liminf (fun n ↦ G n p) atTop ∂(μ.prod volume) :=
        lintegral_congr fun p ↦ (hlim p).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ p, G n p ∂(μ.prod volume)) atTop := lintegral_liminf_le hG
    _ ≤ B := by
        refine liminf_le_of_le (by isBoundedDefault) fun a ha ↦ ?_
        obtain ⟨n, hn⟩ := ha.exists
        refine hn.trans ?_
        rw [lintegral_prod _ (hG n).aemeasurable]
        exact h _ (hε n)

/-- An integral against a kernel depends measurably on further parameters. -/
theorem measurable_kernel_param {Z D X : Type*} [MeasurableSpace Z] [MeasurableSpace D]
    [MeasurableSpace X] (κ : Kernel D X) [IsSFiniteKernel κ] (h : Z → X → ℝ≥0∞)
    (hh : Measurable (Function.uncurry h)) :
    Measurable fun p : Z × D ↦ ∫⁻ x, h p.1 x ∂(κ p.2) := by
  have h1 : Measurable fun q : (Z × D) × X ↦ h q.1.1 q.2 :=
    hh.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h2 := Measurable.lintegral_kernel_prod_right' (κ := κ.comap (Prod.snd : Z × D → D)
    measurable_snd) h1
  simpa only [Kernel.comap_apply] using h2

/-- A square of an integral as a double integral. -/
theorem sq_lintegral {X : Type*} [MeasurableSpace X] (μ : Measure X) (h : X → ℝ≥0∞)
    (hh : Measurable h) (ht : ∀ x, h x ≠ ∞) :
    (∫⁻ x, h x ∂μ) ^ 2 = ∫⁻ x, ∫⁻ x', h x * h x' ∂μ ∂μ := by
  rw [sq, ← lintegral_mul_const _ hh]
  exact lintegral_congr fun x ↦ (lintegral_const_mul' _ _ (ht x)).symm

/-- Products of bumps, integrated over the center of the bump. -/
theorem bump_double {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X] (ζ : Measure Z) [SFinite ζ]
    (μ : Measure X) [SFinite μ] (h : Z → X → ℝ≥0∞) (hh : Measurable (Function.uncurry h))
    (k : ℝ≥0∞) (hk : k ≠ ∞) (G W : X → X → ℝ≥0∞) (hW : Measurable (Function.uncurry W))
    (hWt : ∀ x x', W x x' ≠ ∞) (hG : ∀ x x', ∫⁻ z, h z x * h z x' ∂ζ = k * G x x') :
    ∫⁻ z, (∫⁻ x, ∫⁻ x', h z x * h z x' * W x x' ∂μ ∂μ) ∂ζ =
      k * ∫⁻ x, ∫⁻ x', G x x' * W x x' ∂μ ∂μ := by
  have h1 : Measurable fun q : (Z × X) × X ↦ h q.1.1 q.1.2 * h q.1.1 q.2 * W q.1.2 q.2 :=
    ((hh.comp measurable_fst).mul (hh.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd))).mul (hW.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have h2 : Measurable fun q : Z × X ↦ ∫⁻ x', h q.1 q.2 * h q.1 x' * W q.2 x' ∂μ :=
    h1.lintegral_prod_right'
  rw [lintegral_lintegral_swap (f := fun z x ↦ ∫⁻ x', h z x * h z x' * W x x' ∂μ) h2.aemeasurable,
    ← lintegral_const_mul' _ _ hk]
  refine lintegral_congr fun x ↦ ?_
  have h3 : Measurable fun q : Z × X ↦ h q.1 x * h q.1 q.2 * W x q.2 :=
    h1.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  rw [lintegral_lintegral_swap (f := fun z x' ↦ h z x * h z x' * W x x') h3.aemeasurable,
    ← lintegral_const_mul' _ _ hk]
  refine lintegral_congr fun x' ↦ ?_
  rw [lintegral_mul_const' _ _ (hWt x x'), hG, mul_assoc]

theorem continuous_shB : Continuous fun p : (M → I ⊕ L → ℝ) × (I → L → ℝ) ↦ shB p.1 p.2 := by
  unfold shB; fun_prop

end NullSec
