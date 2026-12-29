-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.SliceTools

/-!
# The energy of the slices

The averaged energy bounds the energy of almost every slice.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

/-- A Gaussian bump around the matrix `Z`. -/
@[irreducible] private noncomputable def bmp (u : ℝ) (Z X : M → I → ℝ) : ℝ :=
  Real.exp (-Real.pi * (2 * msq (X - Z)) / u ^ 2)

private theorem msq_nonneg' (X : M → I → ℝ) : 0 ≤ msq X :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem bmp_pos (u : ℝ) (Z X : M → I → ℝ) : 0 < bmp u Z X := by
  unfold bmp; exact Real.exp_pos _

private theorem bmp_le_one (u : ℝ) (Z X : M → I → ℝ) : bmp u Z X ≤ 1 := by
  unfold bmp
  refine Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg u))
  nlinarith [Real.pi_pos, msq_nonneg' (X - Z)]

private theorem continuous_bmp (u : ℝ) :
    Continuous fun p : (M → I → ℝ) × (M → I → ℝ) ↦ bmp u p.1 p.2 := by
  unfold bmp msq
  simp only [Pi.sub_apply]
  fun_prop

/-- The parallelogram identity. -/
private theorem msq_par (X X' Z : M → I → ℝ) : 2 * msq (X - Z) + 2 * msq (X' - Z) =
    msq (X - X') + 4 * msq (Z - (1 / 2 : ℝ) • (X + X')) := by
  simp only [msq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- The integral of the product of two bumps is a Gaussian of the difference. -/
private theorem bmp_int (u : ℝ) (hu : 0 < u) : ∃ k : ℝ≥0∞, k ≠ 0 ∧ k ≠ ∞ ∧ ∀ X X' : M → I → ℝ,
    ∫⁻ Z, ENNReal.ofReal (bmp u Z X * bmp u Z X') =
      k * ENNReal.ofReal (Real.exp (-Real.pi * msq (X - X') / u ^ 2)) := by
  let f : (M → I → ℝ) → ℝ≥0∞ := fun W ↦ ENNReal.ofReal (Real.exp (-Real.pi * (4 * msq W) / u ^ 2))
  have hfc : Continuous fun W : M → I → ℝ ↦ Real.exp (-Real.pi * (4 * msq W) / u ^ 2) := by
    unfold msq; fun_prop
  have hf : Measurable f := hfc.measurable.ennreal_ofReal
  refine ⟨∫⁻ W, f W, ?_, ?_, fun X X' ↦ ?_⟩
  · intro h
    rw [lintegral_eq_zero_iff hf] at h
    have h1 : ∀ W, f W ≠ 0 := fun W ↦ (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    have h2 : ∀ᵐ W : M → I → ℝ, False := h.mono fun W hW ↦ h1 W hW
    rw [ae_iff] at h2
    simp only [not_false_eq_true, ofPred_true] at h2
    exact (isOpen_univ.measure_pos (volume : Measure (M → I → ℝ)) univ_nonempty).ne' h2
  · have ht : 0 < 2 / u := by positivity
    have h1 := (integrable_gauss (fun _ : M × I ↦ 2 / u) fun _ ↦ ht)
    have h2 : ∫⁻ ζ : M × I → ℝ, ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, (2 / u * ζ i) ^ 2)) ≠ ∞ :=
      ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ζ ↦ (Real.exp_pos _).le)).1 h1.2).ne
    have hgm : Measurable fun ζ : M × I → ℝ ↦
        ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, (2 / u * ζ i) ^ 2)) := by fun_prop
    rw [← mp_unc.lintegral_comp hgm] at h2
    refine ne_of_eq_of_ne (lintegral_congr fun W ↦ ?_) h2
    simp only [f]
    congr 2
    rw [msq_eq_nsq, nsq, mul_div_assoc]
    congr 1
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · have h1 : ∀ Z, ENNReal.ofReal (bmp u Z X * bmp u Z X') =
        ENNReal.ofReal (Real.exp (-Real.pi * msq (X - X') / u ^ 2)) *
          f (Z - (1 / 2 : ℝ) • (X + X')) := fun Z ↦ by
      simp only [f, bmp]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
      congr 2
      rw [← add_div, ← add_div]
      congr 1
      linear_combination (-Real.pi) * msq_par X X' Z
    simp only [h1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sub_right_eq_self f, mul_comm]

/-- Two finite kernels with the same integrals agree almost everywhere. -/
private theorem kernel_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] (μ : Measure X) [IsFiniteMeasure μ]
    (β : Kernel X Y) [IsFiniteKernel β] (ν : Measure Y) [SigmaFinite ν] (Φ : X → Y → ℝ≥0∞)
    (hΦ : Measurable (Function.uncurry Φ)) (hfin : ∀ᵐ x ∂μ, ∫⁻ y, Φ x y ∂ν ≠ ∞)
    (h : ∀ f : X × Y → ℝ≥0∞, Measurable f →
      ∫⁻ x, (∫⁻ y, f (x, y) ∂(β x)) ∂μ = ∫⁻ x, (∫⁻ y, f (x, y) * Φ x y ∂ν) ∂μ) :
    ∀ᵐ x ∂μ, β x = ν.withDensity (Φ x) := by
  classical
  let E : ℕ → Set X := fun N ↦ {x | ∫⁻ y, Φ x y ∂ν ≤ N}
  have hE : ∀ N, MeasurableSet (E N) := fun N ↦
    measurableSet_le hΦ.lintegral_prod_right' measurable_const
  have key : ∀ N, ∀ᵐ x ∂μ, x ∈ E N → β x = ν.withDensity (Φ x) := by
    intro N
    let Φ' : X → Y → ℝ≥0∞ := fun x y ↦ (E N).indicator (fun _ ↦ Φ x y) x
    have hΦ'e : Function.uncurry Φ' = (Prod.fst ⁻¹' E N).indicator (Function.uncurry Φ) := by
      funext p
      by_cases hp : p.1 ∈ E N
      · rw [indicator_of_mem (show p ∈ Prod.fst ⁻¹' E N from hp)]
        change (E N).indicator (fun _ ↦ Φ p.1 p.2) p.1 = Φ p.1 p.2
        exact indicator_of_mem (show p.1 ∈ E N from hp) _
      · rw [indicator_of_notMem (show p ∉ Prod.fst ⁻¹' E N from hp)]
        change (E N).indicator (fun _ ↦ Φ p.1 p.2) p.1 = 0
        exact indicator_of_notMem (show p.1 ∉ E N from hp) _
    have hΦ' : Measurable (Function.uncurry Φ') := by
      rw [hΦ'e]; exact hΦ.indicator (measurable_fst (hE N))
    let κ₁ : Kernel X Y := Kernel.piecewise (hE N) β 0
    let κ₂ : Kernel X Y := (Kernel.const X ν).withDensity Φ'
    have hκ₂ : ∀ x, κ₂ x = ν.withDensity (Φ' x) := fun x ↦ by
      simp only [κ₂]
      rw [Kernel.withDensity_apply _ hΦ', Kernel.const_apply]
    have hκ₂f : IsFiniteKernel κ₂ := ⟨⟨N, ENNReal.natCast_lt_top N, fun x ↦ by
      rw [hκ₂, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      by_cases hx : x ∈ E N
      · simp only [Φ', indicator_of_mem hx]; exact hx
      · simp only [Φ', indicator_of_notMem hx, lintegral_zero]; exact bot_le⟩⟩
    have hκ₁f : IsFiniteKernel κ₁ := inferInstance
    have heq : μ ⊗ₘ κ₁ = μ ⊗ₘ κ₂ := by
      refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
      rw [Measure.lintegral_compProd hf, Measure.lintegral_compProd hf]
      have h3 := h ((Prod.fst ⁻¹' E N).indicator f) (hf.indicator (measurable_fst (hE N)))
      have e1 : ∀ x, ∫⁻ y, f (x, y) ∂(κ₁ x) =
          ∫⁻ y, (Prod.fst ⁻¹' E N).indicator f (x, y) ∂(β x) := fun x ↦ by
        simp only [κ₁, Kernel.piecewise_apply]
        by_cases hx : x ∈ E N
        · rw [if_pos hx]
          exact lintegral_congr fun y ↦
            (indicator_of_mem (show (x, y) ∈ Prod.fst ⁻¹' E N from hx) f).symm
        · rw [if_neg hx]
          have : ∀ y, (Prod.fst ⁻¹' E N).indicator f (x, y) = 0 := fun y ↦
            indicator_of_notMem (show (x, y) ∉ Prod.fst ⁻¹' E N from hx) f
          simp [this]
      have e2 : ∀ x, ∫⁻ y, f (x, y) ∂(κ₂ x) =
          ∫⁻ y, (Prod.fst ⁻¹' E N).indicator f (x, y) * Φ x y ∂ν := fun x ↦ by
        have hfx : Measurable fun y ↦ f (x, y) := hf.comp measurable_prodMk_left
        have hΦx : Measurable (Φ' x) := hΦ'.of_uncurry_left
        rw [hκ₂, lintegral_withDensity_eq_lintegral_mul _ hΦx hfx]
        refine lintegral_congr fun y ↦ ?_
        simp only [Pi.mul_apply, Φ']
        by_cases hx : x ∈ E N
        · rw [indicator_of_mem hx, indicator_of_mem (show (x, y) ∈ Prod.fst ⁻¹' E N from hx),
            mul_comm]
        · rw [indicator_of_notMem hx, indicator_of_notMem
            (show (x, y) ∉ Prod.fst ⁻¹' E N from hx), zero_mul, zero_mul]
      simp only [e1, e2]
      exact h3
    have h4 := Kernel.ae_eq_of_compProd_eq heq
    filter_upwards [h4] with x hx hxE
    have h5 : κ₁ x = β x := by simp only [κ₁, Kernel.piecewise_apply, if_pos hxE]
    have h6 : Φ' x = Φ x := funext fun y ↦ indicator_of_mem hxE _
    rw [← h5, hx, hκ₂, h6]
  filter_upwards [ae_all_iff.2 key, hfin] with x h1 h2
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt h2
  exact h1 N hN.le

private theorem measurable_bmp (u : ℝ) : Measurable fun p : (M → I → ℝ) × (M → I → ℝ) ↦
    ENNReal.ofReal (bmp u p.1 p.2) := (continuous_bmp u).measurable.ennreal_ofReal

/-- The fiber integral of a bump. -/
@[irreducible] private noncomputable def fib (u : ℝ) (ωD : Kernel (I ⊕ M → L → ℝ) (M → I → ℝ))
    (Z : M → I → ℝ) (D : I ⊕ M → L → ℝ) : ℝ≥0∞ := ∫⁻ X, ENNReal.ofReal (bmp u Z X) ∂(ωD D)

private theorem fib_eq (u : ℝ) (ωD : Kernel (I ⊕ M → L → ℝ) (M → I → ℝ)) (Z : M → I → ℝ)
    (D : I ⊕ M → L → ℝ) : fib u ωD Z D = ∫⁻ X, ENNReal.ofReal (bmp u Z X) ∂(ωD D) := by
  unfold fib; rfl

private theorem measurable_fib (u : ℝ) (ωD : Kernel (I ⊕ M → L → ℝ) (M → I → ℝ))
    [IsSFiniteKernel ωD] : Measurable (Function.uncurry (fib u ωD)) := by
  have h3 : Function.uncurry (fib u ωD) = fun p : (M → I → ℝ) × (I ⊕ M → L → ℝ) ↦
      ∫⁻ X, ENNReal.ofReal (bmp u p.1 X) ∂(ωD p.2) := funext fun p ↦ fib_eq u ωD p.1 p.2
  rw [h3]
  exact measurable_kernel_param ωD (fun Z X ↦ ENNReal.ofReal (bmp u Z X)) (measurable_bmp u)

/-- The left side of the theorem through the bumps. -/
private theorem fib_square (u : ℝ) (k : ℝ≥0∞) (hkt : k ≠ ∞)
    (hk : ∀ X X' : M → I → ℝ, ∫⁻ Z, ENNReal.ofReal (bmp u Z X * bmp u Z X') =
      k * ENNReal.ofReal (Real.exp (-Real.pi * msq (X - X') / u ^ 2)))
    (ωD : Kernel (I ⊕ M → L → ℝ) (M → I → ℝ)) [IsSFiniteKernel ωD] :
    k * ∫⁻ D, ∫⁻ X, ∫⁻ X', ENNReal.ofReal (Real.exp (-Real.pi * msq (X - X') / u ^ 2))
      ∂(ωD D) ∂(ωD D) = ∫⁻ Z, ∫⁻ D, fib u ωD Z D ^ 2 := by
  have hF2 : Measurable (Function.uncurry fun Z D ↦ fib u ωD Z D ^ 2) :=
    (measurable_fib u ωD).pow_const 2
  rw [lintegral_lintegral_swap hF2.aemeasurable, ← lintegral_const_mul' _ _ hkt]
  refine lintegral_congr fun D ↦ ?_
  have h1 := bump_double (volume : Measure (M → I → ℝ)) (ωD D)
    (fun Z X ↦ ENNReal.ofReal (bmp u Z X)) (measurable_bmp u) k hkt
    (fun X X' ↦ ENNReal.ofReal (Real.exp (-Real.pi * msq (X - X') / u ^ 2))) (fun _ _ ↦ 1)
    measurable_const (fun _ _ ↦ ENNReal.one_ne_top) fun X X' ↦ by
      rw [← hk]
      exact lintegral_congr fun Z ↦ (ENNReal.ofReal_mul (bmp_pos u Z X).le).symm
  simp only [mul_one] at h1
  rw [← h1]
  refine lintegral_congr fun Z ↦ ?_
  rw [fib_eq]
  exact (sq_lintegral _ _ ((measurable_bmp u).comp measurable_prodMk_left)
    fun X ↦ ENNReal.ofReal_ne_top).symm

set_option maxHeartbeats 800000 in
theorem slice_fiber (b u B : ℝ) (hu : 0 < u) (ω : Measure (M → I ⊕ L → ℝ)) [IsFiniteMeasure ω]
    (hbox : ω (closedBall 0 b)ᶜ = 0)
    (ωD : Kernel (I ⊕ M → L → ℝ) (M → I → ℝ)) [IsSFiniteKernel ωD]
    (hdis : ∀ f : (M → I ⊕ L → ℝ) × (I → L → ℝ) → ℝ≥0∞, Measurable f →
      ∫⁻ A, (∫⁻ Q in closedBall 0 1, f (A, Q)) ∂ω =
        ∫⁻ D, ∫⁻ X, f (glue X D, fun i ↦ D (Sum.inl i)) ∂(ωD D))
    (hE : ∀ ε : ℝ, 0 < ε → ∫⁻ Q in closedBall (0 : I → L → ℝ) 1, (∫⁻ A, ∫⁻ A',
      ENNReal.ofReal (Real.exp (-Real.pi * msq (fstC A - fstC A') / u ^ 2)) *
        ENNReal.ofReal (ε ^ (-(dm M * dm L)) *
          Real.exp (-Real.pi * msq (shB A Q - shB A' Q) / ε ^ 2)) ∂ω ∂ω) ≤ ENNReal.ofReal B) :
    ∫⁻ D, ∫⁻ X, ∫⁻ X', ENNReal.ofReal (Real.exp (-Real.pi * msq (X - X') / u ^ 2))
      ∂(ωD D) ∂(ωD D) ≤ ENNReal.ofReal B := by
  obtain ⟨k, hk0, hkt, hk⟩ := bmp_int (M := M) (I := I) u hu
  set U : Measure (I → L → ℝ) := volume.restrict (closedBall (0 : I → L → ℝ) 1) with hU
  have hUf : IsFiniteMeasure U := ⟨by
    rw [hU, Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  -- the fiber integral of a bump
  obtain ⟨F, hFd⟩ : ∃ F : (M → I → ℝ) → (I ⊕ M → L → ℝ) → ℝ≥0∞, F = fib u ωD := ⟨_, rfl⟩
  have hFe : ∀ Z D, F Z D = ∫⁻ X, ENNReal.ofReal (bmp u Z X) ∂(ωD D) := fun Z D ↦ by
    rw [hFd, fib_eq]
  have hbm := measurable_bmp (M := M) (I := I) u
  have hF : Measurable (Function.uncurry F) := hFd ▸ measurable_fib u ωD
  -- the left side through the bumps
  have hleft := fib_square u k hkt hk ωD
  rw [← hFd] at hleft
  -- the weighted images
  let ωZ : (M → I → ℝ) → Measure (M → I ⊕ L → ℝ) := fun Z ↦
    ω.withDensity fun A ↦ ENNReal.ofReal (bmp u Z (fstC A))
  have hbA : ∀ Z, Measurable fun A : M → I ⊕ L → ℝ ↦ ENNReal.ofReal (bmp u Z (fstC A)) := fun Z ↦
    hbm.comp (measurable_const.prodMk continuous_fstC.measurable)
  have hωZle : ∀ Z, ωZ Z univ ≤ ω univ := fun Z ↦ by
    simp only [ωZ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc _ ≤ ∫⁻ _, 1 ∂ω := lintegral_mono fun A ↦ by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (bmp_le_one _ _ _)
      _ = _ := lintegral_one
  have hωZf : ∀ Z, IsFiniteMeasure (ωZ Z) := fun Z ↦ ⟨(hωZle Z).trans_lt (measure_lt_top _ _)⟩
  let g : (I → L → ℝ) → (M → I ⊕ L → ℝ) → M × L → ℝ := fun Q A ↦ unc (shB A Q)
  have hg : Continuous fun p : (I → L → ℝ) × (M → I ⊕ L → ℝ) ↦ g p.1 p.2 :=
    continuous_unc.comp (continuous_shB.comp continuous_swap)
  have hgQ : ∀ Q, Measurable (g Q) := fun Q ↦ (hg.comp (Continuous.prodMk_right Q)).measurable
  let E : (M → I → ℝ) × (I → L → ℝ) → (M × L → ℝ) → ℝ≥0∞ := fun t ξ ↦
    ‖ft ((ωZ t.1).map (g t.2)) ξ‖ₑ ^ 2
  have hE1 : Measurable (Function.uncurry E) := by
    have h1 := continuous_ft_family (ι := M × L) ω
      (fun (t : (M → I → ℝ) × (I → L → ℝ)) A ↦ bmp u t.1 (fstC A))
      ((continuous_bmp u).comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_fstC.comp continuous_snd)))
      (fun t A ↦ by rw [abs_of_pos (bmp_pos _ _ _)]; exact bmp_le_one _ _ _)
      (fun t ↦ g t.2) (hg.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    have h2 : Function.uncurry E = fun p : ((M → I → ℝ) × (I → L → ℝ)) × (M × L → ℝ) ↦
        ‖∫ A, ((bmp u p.1.1 (fstC A) : ℝ) : ℂ) * Complex.exp
          (((-(2 * Real.pi * ∑ i, g p.1.2 A i * p.2 i) : ℝ) : ℂ) * Complex.I) ∂ω‖ₑ ^ 2 := by
      funext p
      simp only [Function.uncurry, E]
      rw [ft_map' _ (g p.1.2) (hgQ p.1.2)]
      simp only [ωZ]
      rw [integral_withDensity_eq_integral_toReal_smul (hbA _)
        (ae_of_all _ fun A ↦ ENNReal.ofReal_lt_top)]
      congr 2
      refine integral_congr_ae (ae_of_all _ fun A ↦ ?_)
      simp only
      rw [ENNReal.toReal_ofReal (bmp_pos _ _ _).le, Complex.real_smul]
    rw [h2]
    exact h1.measurable.enorm.pow_const 2
  -- the images have the fiber integrals as densities
  have hslice : ∀ Z, ∫⁻ D, F Z D ^ 2 = ∫⁻ Q, (∫⁻ ξ, E (Z, Q) ξ) ∂U := by
    intro Z
    let Φ : (I → L → ℝ) → (M → L → ℝ) → ℝ≥0∞ := fun Q B ↦ F Z (Sum.elim Q B)
    have hFZ : Measurable (F Z) := hF.of_uncurry_left
    have hΦ : Measurable (Function.uncurry Φ) := hFZ.comp measurable_rows
    -- the identity for functions of the two blocks
    have hid : ∀ f : (I → L → ℝ) × (M → L → ℝ) → ℝ≥0∞, Measurable f →
        ∫⁻ Q, (∫⁻ A, f (Q, shB A Q) ∂(ωZ Z)) ∂U = ∫⁻ Q, ∫⁻ B, f (Q, B) * Φ Q B := by
      intro f hf
      have hsh : Measurable fun p : (M → I ⊕ L → ℝ) × (I → L → ℝ) ↦ (p.2, shB p.1 p.2) :=
        measurable_snd.prodMk continuous_shB.measurable
      have hfm : Measurable fun p : (M → I ⊕ L → ℝ) × (I → L → ℝ) ↦
          ENNReal.ofReal (bmp u Z (fstC p.1)) * f (p.2, shB p.1 p.2) :=
        ((hbA Z).comp measurable_fst).mul (hf.comp hsh)
      have h1 := hdis _ hfm
      have h2 : ∫⁻ Q, (∫⁻ A, f (Q, shB A Q) ∂(ωZ Z)) ∂U =
          ∫⁻ A, (∫⁻ Q, ENNReal.ofReal (bmp u Z (fstC A)) * f (Q, shB A Q) ∂U) ∂ω := by
        have h3 : ∀ Q, ∫⁻ A, f (Q, shB A Q) ∂(ωZ Z) =
            ∫⁻ A, ENNReal.ofReal (bmp u Z (fstC A)) * f (Q, shB A Q) ∂ω := fun Q ↦
          lintegral_withDensity_eq_lintegral_mul _ (hbA Z)
            ((hf.comp hsh).comp (measurable_id.prodMk measurable_const))
        simp only [h3]
        exact lintegral_lintegral_swap (f := fun Q A ↦
          ENNReal.ofReal (bmp u Z (fstC A)) * f (Q, shB A Q)) (hfm.comp measurable_swap).aemeasurable
      rw [h2, h1]
      have h4 : ∀ D : I ⊕ M → L → ℝ, ∫⁻ X, ENNReal.ofReal (bmp u Z (fstC (glue X D))) *
          f (fun i ↦ D (Sum.inl i), shB (glue X D) fun i ↦ D (Sum.inl i)) ∂(ωD D) =
          f (fun i ↦ D (Sum.inl i), fun a ↦ D (Sum.inr a)) * F Z D := fun D ↦ by
        have h5 : ∀ X : M → I → ℝ, shB (glue X D) (fun i ↦ D (Sum.inl i)) =
            fun a ↦ D (Sum.inr a) := fun X ↦ by
          have := toD_glue X D
          funext a
          exact congrFun this (Sum.inr a)
        simp only [fstC_glue, h5]
        have h6 : Measurable fun X ↦ ENNReal.ofReal (bmp u Z X) := hbm.comp measurable_prodMk_left
        rw [lintegral_mul_const _ h6, mul_comm, hFe]
      simp only [h4]
      have h7 : Measurable fun D : I ⊕ M → L → ℝ ↦
          f (fun i ↦ D (Sum.inl i), fun a ↦ D (Sum.inr a)) * F Z D := by
        refine (hf.comp (Measurable.prodMk ?_ ?_)).mul hFZ
        · exact measurable_pi_iff.2 fun i ↦ measurable_pi_apply _
        · exact measurable_pi_iff.2 fun i ↦ measurable_pi_apply _
      rw [lintegral_rows _ h7]
      rfl
    -- outside the unit ball nothing remains
    have hout : ∫⁻ Q, ∫⁻ B, Φ Q B ^ 2 = ∫⁻ Q, (∫⁻ B, Φ Q B ^ 2) ∂U := by
      have h1 := hid (fun p ↦ (closedBall (0 : I → L → ℝ) 1)ᶜ.indicator 1 p.1)
        ((measurable_one.indicator measurableSet_closedBall.compl).comp measurable_fst)
      have h2 : ∫⁻ Q, (∫⁻ _A, (closedBall (0 : I → L → ℝ) 1)ᶜ.indicator (1 : (I → L → ℝ) → ℝ≥0∞) Q
          ∂(ωZ Z)) ∂U = 0 := by
        rw [hU, ← lintegral_zero (μ := volume.restrict (closedBall (0 : I → L → ℝ) 1))]
        refine setLIntegral_congr_fun measurableSet_closedBall fun Q hQ ↦ ?_
        have h3 : (closedBall (0 : I → L → ℝ) 1)ᶜ.indicator (1 : (I → L → ℝ) → ℝ≥0∞) Q = 0 :=
          indicator_of_notMem (show Q ∉ (closedBall (0 : I → L → ℝ) 1)ᶜ from fun h ↦ h hQ) _
        rw [h3, lintegral_zero]
      rw [h2] at h1
      have h3 : Measurable fun Q ↦ ∫⁻ B, (closedBall (0 : I → L → ℝ) 1)ᶜ.indicator
          (1 : (I → L → ℝ) → ℝ≥0∞) Q * Φ Q B :=
        (((measurable_one.indicator measurableSet_closedBall.compl).comp measurable_fst).mul
          hΦ).lintegral_prod_right'
      have h4 := (lintegral_eq_zero_iff h3).1 h1.symm
      rw [hU, ← lintegral_indicator measurableSet_closedBall]
      refine lintegral_congr_ae (h4.mono fun Q hQ ↦ ?_)
      by_cases hb : Q ∈ closedBall (0 : I → L → ℝ) 1
      · simp only; rw [indicator_of_mem hb]
      · simp only [Pi.zero_apply] at hQ ⊢
        rw [indicator_of_notMem hb]
        rw [indicator_of_mem (show Q ∈ (closedBall (0 : I → L → ℝ) 1)ᶜ from hb)] at hQ
        simp only [Pi.one_apply, one_mul] at hQ
        have h5 := (lintegral_eq_zero_iff hΦ.of_uncurry_left).1 hQ
        rw [← lintegral_zero (μ := (volume : Measure (M → L → ℝ)))]
        refine lintegral_congr_ae (h5.mono fun B hB ↦ ?_)
        simp only [Pi.zero_apply] at hB ⊢
        rw [hB]; simp
    -- the images as a kernel
    have hshs : Measurable fun p : (I → L → ℝ) × (M → I ⊕ L → ℝ) ↦ shB p.2 p.1 :=
      continuous_shB.measurable.comp measurable_swap
    let β : Kernel (I → L → ℝ) (M → L → ℝ) :=
      (Kernel.id ×ₖ Kernel.const (I → L → ℝ) (ωZ Z)).map fun p ↦ shB p.2 p.1
    have hβ : ∀ Q, β Q = (ωZ Z).map fun A ↦ shB A Q := fun Q ↦ by
      simp only [β]
      rw [Kernel.map_apply _ hshs, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
        Measure.dirac_prod, Measure.map_map hshs measurable_prodMk_left]
      rfl
    have hβf : IsFiniteKernel β := Kernel.IsFiniteKernel.map _ _
    have hshQ : ∀ Q : I → L → ℝ, Measurable fun A : M → I ⊕ L → ℝ ↦ shB A Q := fun Q ↦
      hshs.comp measurable_prodMk_left
    have hUid : ∀ f : (I → L → ℝ) × (M → L → ℝ) → ℝ≥0∞, Measurable f →
        ∫⁻ Q, (∫⁻ B, f (Q, B) ∂(β Q)) ∂U = ∫⁻ Q, (∫⁻ B, f (Q, B) * Φ Q B) ∂U := by
      intro f hf
      have h1 := hid ((Prod.fst ⁻¹' closedBall (0 : I → L → ℝ) 1).indicator f)
        (hf.indicator (measurable_fst measurableSet_closedBall))
      have h2 : ∫⁻ Q, (∫⁻ B, f (Q, B) ∂(β Q)) ∂U = ∫⁻ Q, (∫⁻ A,
          (Prod.fst ⁻¹' closedBall (0 : I → L → ℝ) 1).indicator f (Q, shB A Q) ∂(ωZ Z)) ∂U := by
        rw [hU]
        refine setLIntegral_congr_fun measurableSet_closedBall fun Q hQ ↦ ?_
        have hfQ : Measurable fun B ↦ f (Q, B) := hf.comp measurable_prodMk_left
        rw [hβ, lintegral_map hfQ (hshQ Q)]
        exact lintegral_congr fun A ↦ (indicator_of_mem
          (show (Q, shB A Q) ∈ Prod.fst ⁻¹' closedBall (0 : I → L → ℝ) 1 from hQ) f).symm
      rw [h2, h1, hU, ← lintegral_indicator measurableSet_closedBall]
      refine lintegral_congr fun Q ↦ ?_
      by_cases hQ : Q ∈ closedBall (0 : I → L → ℝ) 1
      · rw [indicator_of_mem hQ]
        exact lintegral_congr fun B ↦ by
          rw [indicator_of_mem (show (Q, B) ∈ Prod.fst ⁻¹' closedBall (0 : I → L → ℝ) 1 from hQ)]
      · rw [indicator_of_notMem hQ]
        have h3 : ∀ B : M → L → ℝ, (Prod.fst ⁻¹' closedBall (0 : I → L → ℝ) 1).indicator f (Q, B) = 0 :=
          fun B ↦ indicator_of_notMem
            (show (Q, B) ∉ Prod.fst ⁻¹' closedBall (0 : I → L → ℝ) 1 from hQ) f
        simp [h3]
    have hΦfin : ∀ᵐ Q ∂U, ∫⁻ B, Φ Q B ≠ ∞ := by
      have h1 := hUid (fun _ ↦ 1) measurable_const
      simp only [lintegral_one, one_mul] at h1
      have h2 : ∫⁻ Q, (∫⁻ B, Φ Q B) ∂U ≠ ∞ := by
        rw [← h1]
        have h3 : ∀ Q, β Q univ ≤ ω univ := fun Q ↦ by
          rw [hβ, Measure.map_apply (hshQ Q) MeasurableSet.univ, preimage_univ]; exact hωZle Z
        refine ((lintegral_mono h3).trans_lt ?_).ne
        rw [lintegral_const]
        exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)
      exact (ae_lt_top hΦ.lintegral_prod_right' h2).mono fun Q hQ ↦ hQ.ne
    have hae := kernel_ae U β volume Φ hΦ hΦfin hUid
    have hrows : ∫⁻ D, F Z D ^ 2 = ∫⁻ Q, ∫⁻ B, Φ Q B ^ 2 :=
      lintegral_rows (fun D ↦ F Z D ^ 2) (hFZ.pow_const 2)
    rw [hrows, hout]
    refine lintegral_congr_ae ?_
    filter_upwards [hae, hΦfin] with Q h1 h2
    -- pass to vectors
    let c : (M × L → ℝ) → M → L → ℝ := fun ξ a l ↦ ξ (a, l)
    have hc : Measurable c := measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun l ↦
      measurable_pi_apply _
    have hcu : ∀ B : M → L → ℝ, c (unc B) = B := fun B ↦ rfl
    have hΦQ : Measurable (Φ Q) := hΦ.of_uncurry_left
    have hΦc : Measurable fun ξ ↦ Φ Q (c ξ) := hΦQ.comp hc
    have h3 : (ωZ Z).map (g Q) = volume.withDensity fun ξ ↦ Φ Q (c ξ) := by
      have h4 : (ωZ Z).map (g Q) = (β Q).map unc := by
        rw [hβ, Measure.map_map continuous_unc.measurable (hshQ Q)]; rfl
      rw [h4, h1]
      refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
      have hfu : Measurable fun B : M → L → ℝ ↦ f (unc B) := hf.comp continuous_unc.measurable
      rw [lintegral_map hf continuous_unc.measurable,
        lintegral_withDensity_eq_lintegral_mul _ hΦQ hfu,
        lintegral_withDensity_eq_lintegral_mul _ hΦc hf, ← mp_unc.lintegral_comp (hΦc.mul hf)]
      rfl
    have h5 : ∫⁻ ξ, Φ Q (c ξ) ≠ ∞ := by
      rw [← mp_unc.lintegral_comp hΦc]; exact h2
    simp only [E]
    rw [h3, plancherel_withDensity _ hΦc h5, ← mp_unc.lintegral_comp (hΦc.pow_const 2)]
    rfl
  -- all scales
  have hbound : ∫⁻ t, (∫⁻ ξ, E t ξ) ∂((volume : Measure (M → I → ℝ)).prod U) ≤
      k * ENNReal.ofReal B := by
    refine energy_sup _ E hE1 _ fun ε hε ↦ ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_right (hE ε hε) _)
    have hEε : Measurable fun t : (M → I → ℝ) × (I → L → ℝ) ↦ ∫⁻ ξ, E t ξ *
        ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, (ε * ξ i) ^ 2)) := by
      have h1 : Measurable fun p : ((M → I → ℝ) × (I → L → ℝ)) × (M × L → ℝ) ↦
          ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, (ε * p.2 i) ^ 2)) := by fun_prop
      exact (hE1.mul h1).lintegral_prod_right'
    rw [lintegral_prod_symm _ hEε.aemeasurable, ← lintegral_const_mul' _ _ hkt]
    refine lintegral_congr fun Q ↦ ?_
    let G : (M → I ⊕ L → ℝ) → (M → I ⊕ L → ℝ) → ℝ≥0∞ := fun A A' ↦
      ENNReal.ofReal (ε ^ (-(dm M * dm L)) *
        Real.exp (-Real.pi * msq (shB A Q - shB A' Q) / ε ^ 2))
    have hGm : Measurable (Function.uncurry G) := by
      have h1 : Continuous fun p : (M → I ⊕ L → ℝ) × (M → I ⊕ L → ℝ) ↦ ε ^ (-(dm M * dm L)) *
          Real.exp (-Real.pi * msq (shB p.1 Q - shB p.2 Q) / ε ^ 2) := by
        unfold msq shB; simp only [Pi.sub_apply]; fun_prop
      exact h1.measurable.ennreal_ofReal
    have e1 : ∀ Z, ∫⁻ ξ, E (Z, Q) ξ *
        ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, (ε * ξ i) ^ 2)) =
        ∫⁻ A, ∫⁻ A', ENNReal.ofReal (bmp u Z (fstC A) * bmp u Z (fstC A')) * G A A' ∂ω ∂ω := by
      intro Z
      simp only [E]
      rw [energy_map (ωZ Z) (g Q) (hgQ Q) ε hε]
      have h1 : ∀ A A' : M → I ⊕ L → ℝ, ENNReal.ofReal (ε ^ (-dm (M × L)) *
          Real.exp (-Real.pi * nsq (g Q A - g Q A') / ε ^ 2)) = G A A' := fun A A' ↦ by
        simp only [G]
        rw [dm_prod, msq_eq_nsq, unc_sub]
      simp only [h1, ωZ]
      have h2 : ∀ A, ∫⁻ A', G A A' ∂(ω.withDensity fun A ↦ ENNReal.ofReal (bmp u Z (fstC A))) =
          ∫⁻ A', ENNReal.ofReal (bmp u Z (fstC A')) * G A A' ∂ω := fun A ↦
        lintegral_withDensity_eq_lintegral_mul _ (hbA Z) hGm.of_uncurry_left
      simp only [h2]
      have h3 : Measurable fun A ↦ ∫⁻ A', ENNReal.ofReal (bmp u Z (fstC A')) * G A A' ∂ω :=
        (((hbA Z).comp measurable_snd).mul hGm).lintegral_prod_right'
      rw [lintegral_withDensity_eq_lintegral_mul _ (hbA Z) h3]
      refine lintegral_congr fun A ↦ ?_
      rw [Pi.mul_apply, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun A' ↦ ?_
      rw [ENNReal.ofReal_mul (bmp_pos _ _ _).le]; ring
    simp only [e1]
    have h5 := bump_double (volume : Measure (M → I → ℝ)) ω
      (fun Z A ↦ ENNReal.ofReal (bmp u Z (fstC A)))
      (hbm.comp (measurable_fst.prodMk (continuous_fstC.measurable.comp measurable_snd))) k hkt
      (fun A A' ↦ ENNReal.ofReal (Real.exp (-Real.pi * msq (fstC A - fstC A') / u ^ 2))) G hGm
      (fun _ _ ↦ ENNReal.ofReal_ne_top) fun A A' ↦ by
        rw [← hk]
        exact lintegral_congr fun Z ↦ (ENNReal.ofReal_mul (bmp_pos u Z _).le).symm
    refine Eq.trans ?_ h5
    refine lintegral_congr fun Z ↦ lintegral_congr fun A ↦ lintegral_congr fun A' ↦ ?_
    rw [ENNReal.ofReal_mul (bmp_pos u Z _).le]
  have hprod : ∫⁻ Z, (∫⁻ Q, (∫⁻ ξ, E (Z, Q) ξ) ∂U) =
      ∫⁻ t, (∫⁻ ξ, E t ξ) ∂((volume : Measure (M → I → ℝ)).prod U) :=
    (lintegral_prod _ hE1.lintegral_prod_right'.aemeasurable).symm
  refine (ENNReal.mul_le_mul_iff_right hk0 hkt).1 ?_
  rw [hleft]
  simp only [hslice]
  rw [hprod]
  exact hbound

end NullSec
