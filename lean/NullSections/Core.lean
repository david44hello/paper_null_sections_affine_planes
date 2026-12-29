-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# Graph coordinates

Points of `ℝᵏ × ℝᵐ` are functions on a sum type `κ ⊕ M`. A matrix `A : M → κ → ℝ` stands for the plane
`V_A = {(u, A u)}`, and `P_A (u, v) = v - A u` has kernel `V_A`. All spaces of functions carry the
supremum norm, which changes neither Hausdorff dimension nor null sets.
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

/-- `P_A (u, v) = v - A u`. -/
def PA (A : M → κ → ℝ) (z : κ ⊕ M → ℝ) : M → ℝ :=
  fun a ↦ z (Sum.inr a) - ∑ i, A a i * z (Sum.inl i)

/-- The transpose of `P_A`, that is, `ζ ↦ (-Aᵀ ζ, ζ)`. -/
def PAt (A : M → κ → ℝ) (ζ : M → ℝ) : κ ⊕ M → ℝ :=
  Sum.elim (fun i ↦ -∑ a, A a i * ζ a) ζ

/-- The points of `K` whose section by the translate of `V_A` has `d`-dimensional measure zero. -/
def nullPts (d : ℝ) (K : Set (κ ⊕ M → ℝ)) (A : M → κ → ℝ) : Set (κ ⊕ M → ℝ) :=
  {x | x ∈ K ∧ μH[d] {z | z ∈ K ∧ PA A z = PA A x} = 0}

/-- The projection to the intermediate space `ℝᴵ × ℝᴹ` along the graph of the matrix `D`. -/
def TD (D : I ⊕ M → L → ℝ) (z : (I ⊕ L) ⊕ M → ℝ) : I ⊕ M → ℝ :=
  Sum.elim (fun i ↦ z (Sum.inl (Sum.inl i)) - ∑ l, D (Sum.inl i) l * z (Sum.inl (Sum.inr l)))
    (fun a ↦ z (Sum.inr a) - ∑ l, D (Sum.inr a) l * z (Sum.inl (Sum.inr l)))

/-- The matrix `A` with first columns `X` for which `P_A = P_X ∘ T_D`. -/
def glue (X : M → I → ℝ) (D : I ⊕ M → L → ℝ) : M → I ⊕ L → ℝ :=
  fun a ↦ Sum.elim (X a) (fun l ↦ D (Sum.inr a) l - ∑ i, X a i * D (Sum.inl i) l)

/-- The Fourier transform of a measure. -/
noncomputable def ft (ρ : Measure (ι → ℝ)) (ξ : ι → ℝ) : ℂ :=
  ∫ x, Complex.exp (((-(2 * Real.pi * ∑ i, x i * ξ i) : ℝ) : ℂ) * Complex.I) ∂ρ

/-- The sum of the squares of the entries. -/
def nsq (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2

/-- `ω(B(x,u)) ≤ C u^e` for `0 < u ≤ 1`. -/
def Growth {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (ω : Measure X) (e C : ℝ) : Prop :=
  ∀ x : X, ∀ u : ℝ, 0 < u → u ≤ 1 → ω (closedBall x u) ≤ ENNReal.ofReal (C * u ^ e)

/-- The index of the half-open dyadic cube of side `2⁻ᴺ` that contains `z`. -/
noncomputable def cell (N : ℕ) (z : ι → ℝ) : ι → ℤ := fun i ↦ ⌊(2 : ℝ) ^ N * z i⌋

/-- The half-open dyadic cube of side `2⁻ᴺ` that contains `z`. -/
def cube (N : ℕ) (z : ι → ℝ) : Set (ι → ℝ) := {w | cell N w = cell N z}

/-- The number of elements of an index type, as a real number. -/
abbrev dm (ι : Type*) [Fintype ι] : ℝ := (Fintype.card ι : ℝ)

theorem PA_TD (X : M → I → ℝ) (D : I ⊕ M → L → ℝ) (z : (I ⊕ L) ⊕ M → ℝ) :
    PA X (TD D z) = PA (glue X D) z := by
  funext a
  simp only [PA, TD, glue, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sum_type, mul_sub, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  have h : ∑ i, ∑ l, X a i * (D (Sum.inl i) l * z (Sum.inl (Sum.inr l))) =
      ∑ l, ∑ i, X a i * D (Sum.inl i) l * z (Sum.inl (Sum.inr l)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h]
  ring

theorem continuous_PA₂ : Continuous fun p : (M → κ → ℝ) × (κ ⊕ M → ℝ) ↦ PA p.1 p.2 := by
  unfold PA; fun_prop

theorem continuous_PA (A : M → κ → ℝ) : Continuous (PA A) := by
  unfold PA; fun_prop

theorem continuous_PAt₂ : Continuous fun p : (M → κ → ℝ) × (M → ℝ) ↦ PAt p.1 p.2 := by
  refine continuous_pi fun i ↦ ?_
  cases i <;> simp only [PAt, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

theorem continuous_TD₂ :
    Continuous fun p : (I ⊕ M → L → ℝ) × ((I ⊕ L) ⊕ M → ℝ) ↦ TD p.1 p.2 := by
  refine continuous_pi fun i ↦ ?_
  cases i <;> simp only [TD, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

theorem continuous_TD (D : I ⊕ M → L → ℝ) : Continuous (TD D : ((I ⊕ L) ⊕ M → ℝ) → _) :=
  continuous_TD₂.comp (Continuous.prodMk_right D)

theorem continuous_glue₂ :
    Continuous fun p : (M → I → ℝ) × (I ⊕ M → L → ℝ) ↦ glue p.1 p.2 := by
  refine continuous_pi fun a ↦ continuous_pi fun i ↦ ?_
  cases i <;> simp only [glue, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

theorem PA_sub (A : M → κ → ℝ) (x z : κ ⊕ M → ℝ) : PA A (x - z) = PA A x - PA A z := by
  funext a
  simp only [PA, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

theorem TD_sub (D : I ⊕ M → L → ℝ) (x z : (I ⊕ L) ⊕ M → ℝ) : TD D (x - z) = TD D x - TD D z := by
  funext a
  cases a <;>
    simp only [TD, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Sum.elim_inl, Sum.elim_inr] <;>
    ring

theorem nsq_nonneg (x : ι → ℝ) : 0 ≤ nsq x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem norm_sq_le_nsq (x : ι → ℝ) : ‖x‖ ^ 2 ≤ nsq x := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [nsq, Subsingleton.elim x 0]
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ ‖x i‖
    have h1 : ‖x‖ = ‖x i‖ :=
      le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi) (norm_le_pi_norm x i)
    rw [h1, Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (f := fun i ↦ x i ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

theorem nsq_le (x : ι → ℝ) : nsq x ≤ dm ι * ‖x‖ ^ 2 := by
  have h : ∀ i ∈ Finset.univ, x i ^ 2 ≤ ‖x‖ ^ 2 := fun i _ ↦ by
    have := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at this
    exact sq_le_sq' (by linarith [neg_abs_le (x i)]) ((le_abs_self _).trans this)
  simpa [nsq, dm] using Finset.sum_le_card_nsmul Finset.univ _ _ h

end NullSec
