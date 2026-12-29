-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Core

/-!
# The change of coordinates for slices

The matrix `A` and the matrix `Q` determine the intermediate space `D`.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

/-- The matrix `Y + X Q`, where `A = (X, Y)`. -/
def shB (A : M → I ⊕ L → ℝ) (Q : I → L → ℝ) : M → L → ℝ :=
  fun a l ↦ A a (Sum.inr l) + ∑ i, A a (Sum.inl i) * Q i l

/-- The matrix of the intermediate space. -/
def toD (A : M → I ⊕ L → ℝ) (Q : I → L → ℝ) : I ⊕ M → L → ℝ := Sum.elim Q (shB A Q)

/-- The first columns. -/
def fstC (A : M → I ⊕ L → ℝ) : M → I → ℝ := fun a i ↦ A a (Sum.inl i)

theorem glue_toD (A : M → I ⊕ L → ℝ) (Q : I → L → ℝ) : glue (fstC A) (toD A Q) = A := by
  funext a i
  cases i <;> simp [glue, fstC, toD, shB]

theorem toD_glue (X : M → I → ℝ) (D : I ⊕ M → L → ℝ) :
    toD (glue X D) (fun i ↦ D (Sum.inl i)) = D := by
  funext a l
  cases a <;> simp [glue, toD, shB]

theorem fstC_glue (X : M → I → ℝ) (D : I ⊕ M → L → ℝ) : fstC (glue X D) = X := by
  funext a i
  simp [glue, fstC]

theorem continuous_toD :
    Continuous fun p : (M → I ⊕ L → ℝ) × (I → L → ℝ) ↦ toD p.1 p.2 := by
  refine continuous_pi fun a ↦ continuous_pi fun l ↦ ?_
  cases a <;> simp only [toD, shB, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

theorem continuous_fstC : Continuous (fstC : (M → I ⊕ L → ℝ) → _) := by
  unfold fstC; fun_prop

/-- The sum of the squares of the entries of a matrix. -/
def msq {J J' : Type*} [Fintype J] [Fintype J'] (X : J → J' → ℝ) : ℝ := ∑ a, ∑ i, X a i ^ 2

end NullSec
