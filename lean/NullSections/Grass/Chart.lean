-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Defs

/-!
# Graph coordinates in Euclidean space

We write `n = k + m` and `ℝⁿ = ℝᵏ × ℝᵐ`. An `m × k` matrix `A` stands for the plane
`V_A = {(u, A u)}`, and `P_A (u, v) = v - A u` has kernel `V_A`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace NullSec.Grass

/-- `ℝᵏ × ℝᵐ` with the maximum of the two Euclidean norms. -/
abbrev Z (k m : ℕ) : Type := E k × E m

/-- Real `m × k` matrices. -/
abbrev Mat (k m : ℕ) : Type := Matrix (Fin m) (Fin k) ℝ

/-- Lebesgue measure on matrices, as a product over the entries. -/
noncomputable instance instMeasureSpaceMat (k m : ℕ) : MeasureSpace (Mat k m) where
  volume := (volume : Measure (Fin m → Fin k → ℝ))

instance instSigmaFiniteMat (k m : ℕ) : SigmaFinite (volume : Measure (Mat k m)) :=
  inferInstanceAs (SigmaFinite (volume : Measure (Fin m → Fin k → ℝ)))

instance instBorelSpaceMat (k m : ℕ) : BorelSpace (Mat k m) :=
  inferInstanceAs (BorelSpace (Fin m → Fin k → ℝ))

variable {k m : ℕ}

/-- `P_A (u, v) = v - A u`. -/
noncomputable def PA (A : Mat k m) (z : Z k m) : E m := z.2 - Matrix.toEuclideanLin A z.1

/-- Matrices with all entries in `[-b, b]`. -/
def box (k m : ℕ) (b : ℝ) : Set (Mat k m) := {A | ∀ i j, |A i j| ≤ b}

end NullSec.Grass
