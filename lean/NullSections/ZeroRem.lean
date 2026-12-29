-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Smooth
public import NullSections.Dual

/-!
# The part above the truncation is small

Low frequencies by the mass, high frequencies by the uniform decay.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

private theorem norm_low (X : M → I → ℝ) (ζ : M → ℝ) : ‖ζ‖ ≤ ‖PAt X ζ‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a ↦ norm_le_pi_norm (PAt X ζ) (Sum.inr a)

/-- The transform of a family of densities is jointly measurable. -/
private theorem measurable_ft_family {T : Type*} [MeasurableSpace T] (F : T × (ι → ℝ) → ℝ≥0∞)
    (hF : Measurable F) (h1 : ∀ t, ∫⁻ w, F (t, w) ≠ ∞) :
    Measurable fun p : T × (ι → ℝ) ↦ ft (volume.withDensity fun w ↦ F (p.1, w)) p.2 := by
  have e1 : (fun p : T × (ι → ℝ) ↦ ft (volume.withDensity fun w ↦ F (p.1, w)) p.2) =
      fun p ↦ ∫ x, ((F (p.1, x)).toReal : ℂ) *
        Complex.exp (((-(2 * Real.pi * ∑ i, x i * p.2 i) : ℝ) : ℂ) * Complex.I) := by
    funext p
    exact ft_withDensity _ (hF.comp measurable_prodMk_left) (h1 p.1) p.2
  rw [e1]
  have hm : Measurable fun q : (T × (ι → ℝ)) × (ι → ℝ) ↦ ((F (q.1.1, q.2)).toReal : ℂ) *
      Complex.exp (((-(2 * Real.pi * ∑ i, q.2 i * q.1.2 i) : ℝ) : ℂ) * Complex.I) := by
    have h2 : Measurable fun q : (T × (ι → ℝ)) × (ι → ℝ) ↦ F (q.1.1, q.2) :=
      hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact (Complex.measurable_ofReal.comp h2.ennreal_toReal).mul (by fun_prop)
  exact (hm.stronglyMeasurable.integral_prod_right').measurable

/-- The transform of the remainder after truncation. -/
private theorem ft_rem_sq (g : (ι → ℝ) → ℝ≥0∞) (hg : Measurable g) (h1 : ∫⁻ x, g x ≠ ∞) (Λ : ℝ≥0∞)
    (ξ : ι → ℝ) : ‖ft (volume.withDensity fun w ↦ g w - min (g w) Λ) ξ‖ₑ ^ 2 ≤
      2 * ‖ft (volume.withDensity g) ξ‖ₑ ^ 2 +
        2 * ‖ft (volume.withDensity fun w ↦ min (g w) Λ) ξ‖ₑ ^ 2 := by
  have hh : Measurable fun w ↦ min (g w) Λ := hg.min measurable_const
  have h2 : ∫⁻ x, min (g x) Λ ≠ ∞ :=
    ne_top_of_le_ne_top h1 (lintegral_mono fun x ↦ min_le_left _ _)
  have h3 : ∫⁻ x, (g x - min (g x) Λ) ≠ ∞ :=
    ne_top_of_le_ne_top h1 (lintegral_mono fun x ↦ tsub_le_self)
  have hc : Continuous fun x : ι → ℝ ↦
      Complex.exp (((-(2 * Real.pi * ∑ i, x i * ξ i) : ℝ) : ℂ) * Complex.I) := by fun_prop
  have hi : ∀ f : (ι → ℝ) → ℝ≥0∞, Measurable f → ∫⁻ x, f x ≠ ∞ → Integrable fun x ↦
      ((f x).toReal : ℂ) * Complex.exp (((-(2 * Real.pi * ∑ i, x i * ξ i) : ℝ) : ℂ) * Complex.I) :=
    fun f hf hf1 ↦ ((integrable_toReal_of_lintegral_ne_top hf.aemeasurable hf1).ofReal).mul_bdd
      (c := 1) hc.aestronglyMeasurable (ae_of_all _ fun x ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have e1 : ft (volume.withDensity fun w ↦ g w - min (g w) Λ) ξ =
      ft (volume.withDensity g) ξ - ft (volume.withDensity fun w ↦ min (g w) Λ) ξ := by
    rw [ft_withDensity (fun w ↦ g w - min (g w) Λ) (hg.sub hh) h3, ft_withDensity _ hg h1,
      ft_withDensity _ hh h2,
      ← integral_sub (hi g hg h1) (hi _ hh h2)]
    refine integral_congr_ae ((ae_lt_top hg h1).mono fun x hx ↦ ?_)
    simp only
    rw [ENNReal.toReal_sub_of_le (min_le_left _ _) hx.ne, Complex.ofReal_sub, sub_mul]
  rw [e1]
  set z := ft (volume.withDensity g) ξ
  set w := ft (volume.withDensity fun w ↦ min (g w) Λ) ξ
  have h4 : ‖z - w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    have h5 := norm_sub_le z w
    nlinarith [sq_nonneg (‖z‖ - ‖w‖), norm_nonneg (z - w), norm_nonneg z, norm_nonneg w]
  calc ‖z - w‖ₑ ^ 2 = ENNReal.ofReal (‖z - w‖ ^ 2) := by
        rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    _ ≤ ENNReal.ofReal (2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2) := ENNReal.ofReal_le_ofReal h4
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul two_pos.le,
          ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_pow (norm_nonneg _),
          ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm, ENNReal.ofReal_ofNat]

/-- The remainder has small mass. -/
private theorem ft_rem_le (g : (ι → ℝ) → ℝ≥0∞) (hg : Measurable g) (h1 : ∫⁻ x, g x ≠ ∞) (Λ : ℝ≥0)
    (hΛ : Λ ≠ 0) (ξ : ι → ℝ) : ‖ft (volume.withDensity fun w ↦ g w - min (g w) Λ) ξ‖ₑ ≤
      (Λ : ℝ≥0∞)⁻¹ * ∫⁻ x, g x ^ 2 := by
  have h3 : ∫⁻ x, (g x - min (g x) Λ) ≠ ∞ :=
    ne_top_of_le_ne_top h1 (lintegral_mono fun x ↦ tsub_le_self)
  have hfin : IsFiniteMeasure ((volume : Measure (ι → ℝ)).withDensity
      fun w ↦ g w - min (g w) Λ) := isFiniteMeasure_withDensity h3
  have hΛ0 : (Λ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hΛ
  calc _ ≤ (volume.withDensity fun w ↦ g w - min (g w) Λ) univ := by
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal (norm_ft_le _ ξ)).trans ?_
        rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ = ∫⁻ x, (g x - min (g x) Λ) := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    _ ≤ ∫⁻ x, (Λ : ℝ≥0∞)⁻¹ * g x ^ 2 := by
        refine lintegral_mono fun x ↦ ?_
        rcases le_total (g x) Λ with h | h
        · rw [min_eq_left h, tsub_self]; exact bot_le
        · calc g x - min (g x) Λ ≤ g x := tsub_le_self
            _ = (Λ : ℝ≥0∞)⁻¹ * (Λ * g x) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hΛ0 ENNReal.coe_ne_top, one_mul]
            _ ≤ (Λ : ℝ≥0∞)⁻¹ * (g x * g x) := by gcongr
            _ = _ := by rw [sq]
    _ = _ := lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hΛ0)

/-- The bound for a sum, for iterated integrals. -/
private theorem split_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (τ : Measure X)
    (σ : Measure Y) [SFinite σ] (a c e : X → Y → ℝ≥0∞) (ha : Measurable (Function.uncurry a))
    (h : ∀ x y, e x y ≤ 2 * a x y + 2 * c x y) :
    ∫⁻ x, (∫⁻ y, e x y ∂σ) ∂τ ≤
      2 * (∫⁻ x, (∫⁻ y, a x y ∂σ) ∂τ) + 2 * ∫⁻ x, (∫⁻ y, c x y ∂σ) ∂τ := by
  have h1 : ∀ x, Measurable fun y ↦ 2 * a x y := fun x ↦ ha.of_uncurry_left.const_mul 2
  have h2 : Measurable fun x ↦ 2 * ∫⁻ y, a x y ∂σ := ha.lintegral_prod_right'.const_mul 2
  calc _ ≤ ∫⁻ x, (2 * (∫⁻ y, a x y ∂σ) + 2 * ∫⁻ y, c x y ∂σ) ∂τ := by
        refine lintegral_mono fun x ↦ ?_
        simp only
        rw [← lintegral_const_mul' _ _ (by norm_num), ← lintegral_const_mul' _ _ (by norm_num),
          ← lintegral_add_left (h1 x)]
        exact lintegral_mono fun y ↦ h x y
    _ = _ := by
        rw [lintegral_add_left h2, lintegral_const_mul' _ _ (by norm_num),
          lintegral_const_mul' _ _ (by norm_num)]

set_option maxHeartbeats 800000 in
theorem rem_small (b b' N θ β R C' : ℝ) (hb : 0 < b) (hN : 0 ≤ N) (h0 : 0 ≤ θ) (h2 : θ < dm I)
    (hβ : dm M - dm I + θ < β)
    (ω' : Kernel (I ⊕ M → L → ℝ) (M → I → ℝ)) (hbox : ∀ D, ω' D (closedBall 0 b)ᶜ = 0)
    (hgr : ∀ D, Growth (ω' D) (dm M * dm I - θ) N)
    (g : (I ⊕ M → L → ℝ) × (I ⊕ M → ℝ) → ℝ≥0∞) (hg : Measurable g)
    (hgR : ∀ D w, w ∉ closedBall 0 R → g (D, w) = 0)
    (hg1 : ∀ᵐ D ∂(volume.restrict (closedBall (0 : I ⊕ M → L → ℝ) b')), ∫⁻ w, g (D, w) ≠ ∞)
    (hg2 : ∫⁻ D in closedBall (0 : I ⊕ M → L → ℝ) b', ∫⁻ w, g (D, w) ^ 2 ≤ ENNReal.ofReal C')
    (hcap : ∀ Λ : ℝ≥0∞, ∫⁻ D in closedBall (0 : I ⊕ M → L → ℝ) b',
      ∫⁻ ξ, ‖ft (volume.withDensity fun w ↦ min (g (D, w)) Λ) ξ‖ₑ ^ 2 *
        ENNReal.ofReal ((1 + ‖ξ‖) ^ β) ≤ ENNReal.ofReal C')
    (η : ℝ) (hη : 0 < η) :
    ∃ Λ : ℝ≥0, ∫⁻ D in closedBall (0 : I ⊕ M → L → ℝ) b', (∫⁻ X, (∫⁻ ζ,
      ‖ft (volume.withDensity fun w ↦ g (D, w) - min (g (D, w)) Λ) (PAt X ζ)‖ₑ) ∂(ω' D)) ≤
        ENNReal.ofReal η := by
  classical
  set β' : ℝ := β + (dm I - θ) with hβ'
  have hβ'm : dm M < β' := by rw [hβ']; linarith
  have hM0 : 0 ≤ dm M := Nat.cast_nonneg _
  have hβ'0 : 0 < β' := by linarith
  set box : Measure (I ⊕ M → L → ℝ) := volume.restrict (closedBall 0 b') with hboxd
  have hboxf : IsFiniteMeasure box := ⟨by
    rw [hboxd, Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  obtain ⟨Cω, hCω, hmass⟩ := mass_le_compact (isCompact_closedBall (0 : M → I → ℝ) b)
    (dm M * dm I - θ) N
  have hω'm : ∀ D, ω' D univ ≤ ENNReal.ofReal Cω := fun D ↦ hmass _ (hbox D) (hgr D)
  have hω'f : ∀ D, IsFiniteMeasure (ω' D) := fun D ↦ ⟨(hω'm D).trans_lt ENNReal.ofReal_lt_top⟩
  have hω'k : IsFiniteKernel ω' := ⟨⟨ENNReal.ofReal Cω, ENNReal.ofReal_lt_top, hω'm⟩⟩
  -- change the function where its integral is infinite
  let Gd : Set (I ⊕ M → L → ℝ) := {D | ∫⁻ w, g (D, w) < ∞}
  have hGd : MeasurableSet Gd := measurableSet_lt hg.lintegral_prod_right' measurable_const
  let g₀ : (I ⊕ M → L → ℝ) × (I ⊕ M → ℝ) → ℝ≥0∞ := (Prod.fst ⁻¹' Gd).indicator g
  have hg₀ : Measurable g₀ := hg.indicator (measurable_fst hGd)
  have hg₀1 : ∀ D ∈ Gd, ∀ w, g₀ (D, w) = g (D, w) := fun D hD w ↦
    indicator_of_mem (show (D, w) ∈ Prod.fst ⁻¹' Gd from hD) _
  have hg₀2 : ∀ D ∉ Gd, ∀ w, g₀ (D, w) = 0 := fun D hD w ↦
    indicator_of_notMem (show (D, w) ∉ Prod.fst ⁻¹' Gd from hD) _
  have hg₀f : ∀ D, ∫⁻ w, g₀ (D, w) ≠ ∞ := fun D ↦ by
    by_cases hD : D ∈ Gd
    · simp only [hg₀1 D hD]; exact (show ∫⁻ w, g (D, w) < ∞ from hD).ne
    · simp only [hg₀2 D hD, lintegral_zero]; exact ENNReal.zero_ne_top
  have hGae : ∀ᵐ D ∂box, D ∈ Gd := hg1.mono fun D hD ↦ lt_top_iff_ne_top.2 hD
  -- the three transforms
  let fg : (I ⊕ M → L → ℝ) → (I ⊕ M → ℝ) → ℂ := fun D ξ ↦ ft (volume.withDensity fun w ↦ g₀ (D, w)) ξ
  let fh : ℝ≥0∞ → (I ⊕ M → L → ℝ) → (I ⊕ M → ℝ) → ℂ := fun Λ D ξ ↦
    ft (volume.withDensity fun w ↦ min (g₀ (D, w)) Λ) ξ
  let fe : ℝ≥0∞ → (I ⊕ M → L → ℝ) → (I ⊕ M → ℝ) → ℂ := fun Λ D ξ ↦
    ft (volume.withDensity fun w ↦ g₀ (D, w) - min (g₀ (D, w)) Λ) ξ
  have hfe : ∀ Λ, Measurable fun p : (I ⊕ M → L → ℝ) × (I ⊕ M → ℝ) ↦ fe Λ p.1 p.2 := fun Λ ↦
    measurable_ft_family (fun p ↦ g₀ p - min (g₀ p) Λ) (hg₀.sub (hg₀.min measurable_const))
      fun D ↦ ne_top_of_le_ne_top (hg₀f D) (lintegral_mono fun w ↦ tsub_le_self)
  have hfg : Measurable fun p : (I ⊕ M → L → ℝ) × (I ⊕ M → ℝ) ↦ fg p.1 p.2 :=
    measurable_ft_family g₀ hg₀ hg₀f
  have hfh : ∀ Λ, Measurable fun p : (I ⊕ M → L → ℝ) × (I ⊕ M → ℝ) ↦ fh Λ p.1 p.2 := fun Λ ↦
    measurable_ft_family (fun p ↦ min (g₀ p) Λ) (hg₀.min measurable_const)
      fun D ↦ ne_top_of_le_ne_top (hg₀f D) (lintegral_mono fun w ↦ min_le_left _ _)
  -- the weighted energy along the planes
  obtain ⟨C₅, hC₅, h5⟩ := restrict_gen (M := M) (κ := I) b N θ R β' hb hN h0 h2 hβ'0.le
  let wt : (M → ℝ) → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal ((1 + ‖ζ‖) ^ β')
  have hwt : Measurable wt := by
    have : Measurable fun ζ : M → ℝ ↦ (1 + ‖ζ‖) ^ β' := by fun_prop
    exact this.ennreal_ofReal
  let ψ : (I ⊕ M → ℝ) → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal ((1 + ‖ξ‖) ^ β')
  have hψ : Measurable ψ := by
    have : Measurable fun ζ : I ⊕ M → ℝ ↦ (1 + ‖ζ‖) ^ β' := by fun_prop
    exact this.ennreal_ofReal
  have hcomp : ∀ X ∈ closedBall (0 : M → I → ℝ) b, ∀ ζ ξ,
      wt ζ ≤ ψ ξ * ENNReal.ofReal ((1 + ‖ξ - PAt X ζ‖) ^ β') := by
    intro X _ ζ ξ
    simp only [wt, ψ]
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hβ'0.le)
    have h6 := norm_low X ζ
    have h7 : ‖PAt X ζ‖ ≤ ‖ξ‖ + ‖ξ - PAt X ζ‖ := by
      have := norm_sub_le ξ (ξ - PAt X ζ)
      rwa [sub_sub_cancel] at this
    nlinarith [norm_nonneg ξ, norm_nonneg (ξ - PAt X ζ)]
  have hplane : ∀ (D : I ⊕ M → L → ℝ) (f : (I ⊕ M → ℝ) → ℝ≥0∞), Measurable f → ∫⁻ w, f w ≠ ∞ →
      (∀ w, w ∉ closedBall 0 R → f w = 0) →
      ∫⁻ X, (∫⁻ ζ, wt ζ * ‖ft (volume.withDensity f) (PAt X ζ)‖ₑ ^ 2) ∂(ω' D) ≤
        ENNReal.ofReal C₅ * ∫⁻ ξ, ‖ft (volume.withDensity f) ξ‖ₑ ^ 2 *
          ENNReal.ofReal ((1 + ‖ξ‖) ^ β) := by
    intro D f hf hf1 hfR
    have hfin : IsFiniteMeasure ((volume : Measure (I ⊕ M → ℝ)).withDensity f) :=
      isFiniteMeasure_withDensity hf1
    have hsupp : (volume.withDensity f) (closedBall 0 R)ᶜ = 0 := by
      rw [withDensity_apply _ measurableSet_closedBall.compl]
      exact (setLIntegral_congr_fun measurableSet_closedBall.compl fun w hw ↦ hfR w hw).trans
        lintegral_zero
    refine (h5 (ω' D) (hω'f D) (hbox D) (hgr D) _ hfin hsupp wt ψ hwt hψ hcomp).trans
      (le_of_eq ?_)
    congr 1
    refine lintegral_congr fun ξ ↦ ?_
    simp only [ψ]
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by positivity), mul_comm]
    congr 3
    rw [hβ']; ring
  have hg₀R : ∀ D w, w ∉ closedBall 0 R → g₀ (D, w) = 0 := fun D w hw ↦ by
    by_cases hD : D ∈ Gd
    · rw [hg₀1 D hD, hgR D w hw]
    · exact hg₀2 D hD w
  set K : ℝ≥0∞ := 4 * (ENNReal.ofReal C₅ * ENNReal.ofReal C') with hK
  have hKt : K ≠ ∞ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hPAtm : Measurable fun q : ((I ⊕ M → L → ℝ) × (M → I → ℝ)) × (M → ℝ) ↦
      (q.1.1, PAt q.1.2 q.2) :=
    (measurable_fst.comp measurable_fst).prodMk (continuous_PAt₂.measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have henergy : ∀ Λ : ℝ≥0∞, ∫⁻ D, (∫⁻ X, (∫⁻ ζ, wt ζ * ‖fe Λ D (PAt X ζ)‖ₑ ^ 2) ∂(ω' D)) ∂box ≤ K := by
    intro Λ
    have hstep : ∀ D, ∫⁻ X, (∫⁻ ζ, wt ζ * ‖fe Λ D (PAt X ζ)‖ₑ ^ 2) ∂(ω' D) ≤
        2 * (ENNReal.ofReal C₅ * ∫⁻ ξ, ‖fg D ξ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ξ‖) ^ β)) +
        2 * (ENNReal.ofReal C₅ * ∫⁻ ξ, ‖fh Λ D ξ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ξ‖) ^ β)) := by
      intro D
      have hgD : Measurable fun w ↦ g₀ (D, w) := hg₀.comp measurable_prodMk_left
      have hhD : Measurable fun w ↦ min (g₀ (D, w)) Λ := hgD.min measurable_const
      have hh1 : ∫⁻ w, min (g₀ (D, w)) Λ ≠ ∞ :=
        ne_top_of_le_ne_top (hg₀f D) (lintegral_mono fun w ↦ min_le_left _ _)
      have e1 := hplane D _ hgD (hg₀f D) (hg₀R D)
      have e2 := hplane D _ hhD hh1 fun w hw ↦ by rw [hg₀R D w hw]; exact min_eq_left bot_le
      have m1 : Measurable fun q : (M → I → ℝ) × (M → ℝ) ↦ wt q.2 * ‖fg D (PAt q.1 q.2)‖ₑ ^ 2 :=
        (hwt.comp measurable_snd).mul (((hfg.comp ((measurable_const (a := D)).prodMk
          continuous_PAt₂.measurable)).enorm).pow_const 2)
      refine (split_bound (ω' D) volume (fun X ζ ↦ wt ζ * ‖fg D (PAt X ζ)‖ₑ ^ 2)
        (fun X ζ ↦ wt ζ * ‖fh Λ D (PAt X ζ)‖ₑ ^ 2) _ m1 fun X ζ ↦ ?_).trans
        (add_le_add (mul_le_mul_right e1 _) (mul_le_mul_right e2 _))
      refine (mul_le_mul_right (ft_rem_sq _ hgD (hg₀f D) Λ (PAt X ζ)) _).trans (le_of_eq ?_)
      rw [mul_add, mul_left_comm, mul_left_comm (wt ζ)]
    have hcapg : ∀ Λ' : ℝ≥0∞, ∫⁻ D, (∫⁻ ξ, ‖fh Λ' D ξ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ξ‖) ^ β)) ∂box ≤
        ENNReal.ofReal C' := by
      intro Λ'
      refine le_trans (le_of_eq (lintegral_congr_ae (hGae.mono fun D hD ↦ ?_))) (hcap Λ')
      simp only [fh, hg₀1 D hD]
    have hcapt : ∫⁻ D, (∫⁻ ξ, ‖fg D ξ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ξ‖) ^ β)) ∂box ≤
        ENNReal.ofReal C' := by
      have h6 := hcapg ∞
      simp only [fh, min_eq_left le_top] at h6
      exact h6
    have m3 : Measurable fun D ↦ ∫⁻ ξ, ‖fg D ξ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ξ‖) ^ β) := by
      have h7 : Measurable fun p : (I ⊕ M → L → ℝ) × (I ⊕ M → ℝ) ↦ (1 + ‖p.2‖) ^ β := by fun_prop
      exact ((hfg.enorm.pow_const 2).mul h7.ennreal_ofReal).lintegral_prod_right'
    refine (lintegral_mono hstep).trans ?_
    rw [lintegral_add_left ((m3.const_mul _).const_mul 2), lintegral_const_mul' 2 _ (by norm_num),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' 2 _ (by norm_num),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ 2 * (ENNReal.ofReal C₅ * ENNReal.ofReal C') +
          2 * (ENNReal.ofReal C₅ * ENNReal.ofReal C') := by
          exact add_le_add (mul_le_mul_right (mul_le_mul_right hcapt _) _)
            (mul_le_mul_right (mul_le_mul_right (hcapg Λ) _) _)
      _ = K := by rw [hK]; ring
  -- the joint measure
  let jm : Measure ((I ⊕ M → L → ℝ) × (M → I → ℝ)) := box ⊗ₘ ω'
  have hjm : ∀ F : (I ⊕ M → L → ℝ) × (M → I → ℝ) → ℝ≥0∞, Measurable F →
      ∫⁻ q, F q ∂jm = ∫⁻ D, (∫⁻ X, F (D, X) ∂(ω' D)) ∂box := fun F hF ↦
    Measure.lintegral_compProd hF
  have hjmf : jm univ ≤ box univ * ENNReal.ofReal Cω := by
    have h6 := hjm (fun _ ↦ 1) measurable_const
    simp only [lintegral_one] at h6
    rw [h6]
    calc _ ≤ ∫⁻ _, ENNReal.ofReal Cω ∂box := lintegral_mono hω'm
      _ = _ := by rw [lintegral_const, mul_comm]
  have hjmfin : IsFiniteMeasure jm := ⟨hjmf.trans_lt
    (ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top)⟩
  set S : ℝ≥0∞ := jm univ with hS
  have hSt : S ≠ ∞ := measure_ne_top _ _
  -- the tail of the weight
  let w' : (M → ℝ) → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal ((1 + ‖ζ‖) ^ (-β'))
  have hw' : Measurable w' := by
    have : Measurable fun ζ : M → ℝ ↦ (1 + ‖ζ‖) ^ (-β') := by fun_prop
    exact this.ennreal_ofReal
  have hw'i : ∫⁻ ζ, w' ζ ≠ ∞ := by
    have h6 : Integrable fun ζ : M → ℝ ↦ (1 + ‖ζ‖) ^ (-β') :=
      integrable_one_add_norm (by rw [Module.finrank_fintype_fun_eq_card]; exact hβ'm)
    exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ζ ↦ by positivity)).1 h6.2).ne
  let tl : ℕ → ℝ≥0∞ := fun H ↦ ∫⁻ ζ in (closedBall (0 : M → ℝ) H)ᶜ, w' ζ
  have htl : Tendsto tl atTop (𝓝 0) := by
    have h6 : Tendsto (fun H : ℕ ↦ ∫⁻ ζ, (closedBall (0 : M → ℝ) H)ᶜ.indicator w' ζ) atTop
        (𝓝 (∫⁻ _ : M → ℝ, 0)) := by
      refine tendsto_lintegral_of_dominated_convergence w'
        (fun H ↦ hw'.indicator measurableSet_closedBall.compl)
        (fun H ↦ ae_of_all _ fun ζ ↦ indicator_le_self' (fun _ _ ↦ bot_le) ζ) hw'i
        (ae_of_all _ fun ζ ↦ ?_)
      obtain ⟨H₀, hH₀⟩ := exists_nat_ge ‖ζ‖
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨H₀, fun H hH ↦ ?_⟩)
      refine (indicator_of_notMem (show ζ ∉ (closedBall (0 : M → ℝ) H)ᶜ from fun h ↦ h ?_) _).symm
      rw [mem_closedBall_zero_iff]
      exact hH₀.trans (by exact_mod_cast hH)
    rw [lintegral_zero] at h6
    refine h6.congr fun H ↦ ?_
    exact lintegral_indicator measurableSet_closedBall.compl _
  -- the part of high frequencies
  have hhigh : ∀ (Λ : ℝ≥0∞) (H : ℕ), (∫⁻ q, (∫⁻ ζ in (closedBall (0 : M → ℝ) H)ᶜ,
      ‖fe Λ q.1 (PAt q.2 ζ)‖ₑ) ∂jm) ^ 2 ≤ S * tl H * K := by
    intro Λ H
    set τ : Measure (M → ℝ) := volume.restrict (closedBall (0 : M → ℝ) H)ᶜ with hτ
    have hφm : Measurable fun p : ((I ⊕ M → L → ℝ) × (M → I → ℝ)) × (M → ℝ) ↦
        ‖fe Λ p.1.1 (PAt p.1.2 p.2)‖ₑ := ((hfe Λ).comp hPAtm).enorm
    let v₁ : (M → ℝ) → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal ((1 + ‖ζ‖) ^ (-(β' / 2)))
    let v₂ : (M → ℝ) → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal ((1 + ‖ζ‖) ^ (β' / 2))
    have hv₁ : Measurable v₁ := by
      have : Measurable fun ζ : M → ℝ ↦ (1 + ‖ζ‖) ^ (-(β' / 2)) := by fun_prop
      exact this.ennreal_ofReal
    have hv₂ : Measurable v₂ := by
      have : Measurable fun ζ : M → ℝ ↦ (1 + ‖ζ‖) ^ (β' / 2) := by fun_prop
      exact this.ennreal_ofReal
    have hv12 : ∀ ζ, v₁ ζ * v₂ ζ = 1 := fun ζ ↦ by
      simp only [v₁, v₂]
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by positivity), neg_add_cancel,
        Real.rpow_zero, ENNReal.ofReal_one]
    have hv1 : ∀ ζ, v₁ ζ ^ 2 = w' ζ := fun ζ ↦ by
      simp only [v₁, w']
      rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 2; push_cast; ring
    have hv2 : ∀ ζ, v₂ ζ ^ 2 = wt ζ := fun ζ ↦ by
      simp only [v₂, wt]
      rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 2; push_cast; ring
    have e1 : ∫⁻ q, (∫⁻ ζ, ‖fe Λ q.1 (PAt q.2 ζ)‖ₑ ∂τ) ∂jm =
        ∫⁻ p, v₁ p.2 * (v₂ p.2 * ‖fe Λ p.1.1 (PAt p.1.2 p.2)‖ₑ) ∂(jm.prod τ) := by
      have hpm : Measurable fun p : ((I ⊕ M → L → ℝ) × (M → I → ℝ)) × (M → ℝ) ↦
          v₁ p.2 * (v₂ p.2 * ‖fe Λ p.1.1 (PAt p.1.2 p.2)‖ₑ) :=
        (hv₁.comp measurable_snd).mul ((hv₂.comp measurable_snd).mul hφm)
      rw [lintegral_prod _ hpm.aemeasurable]
      refine lintegral_congr fun q ↦ lintegral_congr fun ζ ↦ ?_
      simp only
      rw [← mul_assoc, hv12, one_mul]
    rw [e1]
    refine (cs_lintegral (jm.prod τ) (hv₁.comp measurable_snd).aemeasurable
      ((hv₂.comp measurable_snd).mul hφm).aemeasurable).trans ?_
    refine mul_le_mul' (le_of_eq ?_) ?_
    · simp only [Function.comp, hv1]
      have hw2 : Measurable fun x : ((I ⊕ M → L → ℝ) × (M → I → ℝ)) × (M → ℝ) ↦ w' x.2 :=
        hw'.comp measurable_snd
      rw [lintegral_prod _ hw2.aemeasurable]
      simp only [lintegral_const]
      rw [mul_comm]
    · have e2 : ∀ p : ((I ⊕ M → L → ℝ) × (M → I → ℝ)) × (M → ℝ),
          (((v₂ ∘ Prod.snd) * fun p ↦ ‖fe Λ p.1.1 (PAt p.1.2 p.2)‖ₑ :
            ((I ⊕ M → L → ℝ) × (M → I → ℝ)) × (M → ℝ) → ℝ≥0∞) p) ^ 2 =
            wt p.2 * ‖fe Λ p.1.1 (PAt p.1.2 p.2)‖ₑ ^ 2 := fun p ↦ by
        rw [Pi.mul_apply, mul_pow, Function.comp, hv2]
      have m4 : Measurable fun p : ((I ⊕ M → L → ℝ) × (M → I → ℝ)) × (M → ℝ) ↦
          wt p.2 * ‖fe Λ p.1.1 (PAt p.1.2 p.2)‖ₑ ^ 2 :=
        (hwt.comp measurable_snd).mul (hφm.pow_const 2)
      calc _ = ∫⁻ p, wt p.2 * ‖fe Λ p.1.1 (PAt p.1.2 p.2)‖ₑ ^ 2 ∂(jm.prod τ) :=
            lintegral_congr e2
        _ = ∫⁻ q, (∫⁻ ζ, wt ζ * ‖fe Λ q.1 (PAt q.2 ζ)‖ₑ ^ 2 ∂τ) ∂jm :=
            lintegral_prod _ m4.aemeasurable
        _ ≤ ∫⁻ q, (∫⁻ ζ, wt ζ * ‖fe Λ q.1 (PAt q.2 ζ)‖ₑ ^ 2) ∂jm :=
            lintegral_mono fun q ↦ setLIntegral_le_lintegral _ _
        _ = _ := hjm _ m4.lintegral_prod_right'
        _ ≤ K := henergy Λ
  -- the part of low frequencies
  have hlowf : ∀ (Λ : ℝ≥0) (H : ℕ), Λ ≠ 0 → ∫⁻ q, (∫⁻ ζ in closedBall (0 : M → ℝ) H,
      ‖fe Λ q.1 (PAt q.2 ζ)‖ₑ) ∂jm ≤ (Λ : ℝ≥0∞)⁻¹ *
        (volume (closedBall (0 : M → ℝ) H) * (ENNReal.ofReal Cω * ENNReal.ofReal C')) := by
    intro Λ H hΛ
    have hΛ0 : (Λ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hΛ
    have hφm : Measurable fun p : ((I ⊕ M → L → ℝ) × (M → I → ℝ)) × (M → ℝ) ↦
        ‖fe Λ p.1.1 (PAt p.1.2 p.2)‖ₑ := ((hfe Λ).comp hPAtm).enorm
    set v := volume (closedBall (0 : M → ℝ) H) with hv
    have hvt : v ≠ ∞ := (isCompact_closedBall _ _).measure_lt_top.ne
    rw [hjm _ hφm.lintegral_prod_right']
    have h6 : ∀ᵐ D ∂box, ∫⁻ X, (∫⁻ ζ in closedBall (0 : M → ℝ) H, ‖fe Λ D (PAt X ζ)‖ₑ) ∂(ω' D) ≤
        ((Λ : ℝ≥0∞)⁻¹ * (v * ENNReal.ofReal Cω)) * ∫⁻ w, g (D, w) ^ 2 := by
      filter_upwards [hGae] with D hD
      have hgD : Measurable fun w ↦ g₀ (D, w) := hg₀.comp measurable_prodMk_left
      calc _ ≤ ∫⁻ _, (∫⁻ _ in closedBall (0 : M → ℝ) H,
            (Λ : ℝ≥0∞)⁻¹ * ∫⁻ w, g₀ (D, w) ^ 2) ∂(ω' D) :=
            lintegral_mono fun X ↦ lintegral_mono fun ζ ↦ ft_rem_le _ hgD (hg₀f D) Λ hΛ _
        _ = (Λ : ℝ≥0∞)⁻¹ * (∫⁻ w, g₀ (D, w) ^ 2) * v * ω' D univ := by
            rw [lintegral_const, setLIntegral_const]
        _ ≤ (Λ : ℝ≥0∞)⁻¹ * (∫⁻ w, g₀ (D, w) ^ 2) * v * ENNReal.ofReal Cω := by
            gcongr; exact hω'm D
        _ = _ := by simp only [hg₀1 D hD]; ring
    refine (lintegral_mono_ae h6).trans ?_
    have h7 : (Λ : ℝ≥0∞)⁻¹ * (v * ENNReal.ofReal Cω) ≠ ∞ := ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.2 hΛ0) (ENNReal.mul_ne_top hvt ENNReal.ofReal_ne_top)
    rw [lintegral_const_mul' _ _ h7]
    refine (mul_le_mul_right hg2 _).trans (le_of_eq (by ring))
  -- choose the cut in the frequencies, then the height of the truncation
  set δ : ℝ≥0∞ := ENNReal.ofReal (η / 2) with hδ
  have hδ0 : 0 < δ := ENNReal.ofReal_pos.2 (by linarith)
  obtain ⟨H, hH⟩ : ∃ H : ℕ, S * tl H * K ≤ δ ^ 2 := by
    have h6 : Tendsto (fun H ↦ S * tl H * K) atTop (𝓝 (S * 0 * K)) :=
      ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul htl (Or.inr hSt)) (Or.inr hKt)
    rw [mul_zero, zero_mul] at h6
    exact ((tendsto_order.1 h6).2 (δ ^ 2) (ENNReal.pow_pos hδ0 2)).exists.imp fun _ h ↦ h.le
  set Z : ℝ≥0∞ := volume (closedBall (0 : M → ℝ) H) * (ENNReal.ofReal Cω * ENNReal.ofReal C') with hZ
  have hZt : Z ≠ ∞ := ENNReal.mul_ne_top (isCompact_closedBall _ _).measure_lt_top.ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * Z ≤ δ := by
    have h6 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * Z) atTop (𝓝 (0 * Z)) :=
      ENNReal.Tendsto.mul_const
        (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)) (Or.inr hZt)
    rw [zero_mul] at h6
    exact ((tendsto_order.1 h6).2 δ hδ0).exists.imp fun _ h ↦ h.le
  refine ⟨((n + 1 : ℕ) : ℝ≥0), ?_⟩
  set Λ : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0) with hΛ
  have hΛne : Λ ≠ 0 := by rw [hΛ]; exact_mod_cast Nat.succ_ne_zero n
  have hφm : Measurable fun p : ((I ⊕ M → L → ℝ) × (M → I → ℝ)) × (M → ℝ) ↦
      ‖fe Λ p.1.1 (PAt p.1.2 p.2)‖ₑ := ((hfe Λ).comp hPAtm).enorm
  have hconv : ∫⁻ D, (∫⁻ X, (∫⁻ ζ,
      ‖ft (volume.withDensity fun w ↦ g (D, w) - min (g (D, w)) Λ) (PAt X ζ)‖ₑ) ∂(ω' D)) ∂box =
      ∫⁻ q, (∫⁻ ζ, ‖fe Λ q.1 (PAt q.2 ζ)‖ₑ) ∂jm := by
    rw [hjm _ hφm.lintegral_prod_right']
    refine lintegral_congr_ae (hGae.mono fun D hD ↦ ?_)
    simp only [fe, hg₀1 D hD]
  rw [hconv]
  have hsplit : ∀ q : (I ⊕ M → L → ℝ) × (M → I → ℝ), ∫⁻ ζ, ‖fe Λ q.1 (PAt q.2 ζ)‖ₑ =
      (∫⁻ ζ in closedBall (0 : M → ℝ) H, ‖fe Λ q.1 (PAt q.2 ζ)‖ₑ) +
        ∫⁻ ζ in (closedBall (0 : M → ℝ) H)ᶜ, ‖fe Λ q.1 (PAt q.2 ζ)‖ₑ := fun q ↦
    (lintegral_add_compl _ measurableSet_closedBall).symm
  simp only [hsplit]
  rw [lintegral_add_left hφm.lintegral_prod_right']
  have h8 : ∫⁻ q, (∫⁻ ζ in (closedBall (0 : M → ℝ) H)ᶜ, ‖fe Λ q.1 (PAt q.2 ζ)‖ₑ) ∂jm ≤ δ := by
    have h9 := (hhigh Λ H).trans hH
    rw [← ENNReal.rpow_le_rpow_iff (z := 2) two_pos, ENNReal.rpow_two, ENNReal.rpow_two]
    exact h9
  have h10 : ∫⁻ q, (∫⁻ ζ in closedBall (0 : M → ℝ) H, ‖fe Λ q.1 (PAt q.2 ζ)‖ₑ) ∂jm ≤ δ := by
    refine (hlowf Λ H hΛne).trans (le_trans (le_of_eq ?_) hn)
    rw [hΛ, ENNReal.coe_natCast]
  calc _ ≤ δ + δ := add_le_add h10 h8
    _ = ENNReal.ofReal η := by
        rw [hδ, ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring

end NullSec
