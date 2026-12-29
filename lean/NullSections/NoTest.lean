-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.ExceptCore
public import NullSections.SmallCore
public import NullSections.Reduce

/-!
# There are no test measures

The two cases of the codimension, for index sets of a given size.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

theorem Growth.mono {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {ω : Measure X}
    {e e' C : ℝ} (h : Growth ω e C) (hC : 0 ≤ C) (he : e' ≤ e) : Growth ω e' C := fun x u hu hu1 ↦
  (h x u hu hu1).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hu hu1 he) hC))

/-- No family of test measures exists for the matrices with index set `κ`. -/
def NoTest (κ : Type) [Fintype κ] (m j : ℕ) (e s : ℝ) : Prop :=
  ∀ (C Cσ : ℝ) (K : Set (κ ⊕ Fin m → ℝ)) (ω : Measure (Fin m → κ → ℝ))
    (σ : Kernel (Fin m → κ → ℝ) (κ ⊕ Fin m → ℝ)), 0 ≤ C → 0 ≤ Cσ → IsCompact K →
    IsFiniteMeasure ω → ω (closedBall 0 1)ᶜ = 0 → Growth ω e C → (∀ A, σ A univ ≤ 1) →
    (∀ A, σ A Kᶜ = 0) → (∀ A, Growth (σ A) s Cσ) →
    (∀ᵐ A ∂ω, ∀ᵐ x ∂σ A, x ∈ nullPts j K A) → ∀ᵐ A ∂ω, σ A = 0

theorem noTest_except (m k j : ℕ) (hm : 1 ≤ m) (hmj : m ≤ j) (hjk : j < k) :
    ∃ (κ : Type) (_ : Fintype κ), Fintype.card κ = k ∧ ∀ δ θ' s : ℝ, 0 < δ → δ < 1 → 0 ≤ θ' →
      (θ' < (j : ℝ) - m + if m = 1 then δ ^ 2 / ((m : ℝ) + j) else δ / ((m : ℝ) + j)) →
      (m : ℝ) + j + δ < s → NoTest κ m j ((m : ℝ) * k - θ') s := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmjR : (m : ℝ) ≤ j := by exact_mod_cast hmj
  have hp : (0 : ℝ) < (m : ℝ) + j := by linarith
  obtain ⟨l, rfl⟩ : ∃ l, k = j + l := ⟨k - j, by omega⟩
  have hchoice : ∀ δ θ' : ℝ, 0 < δ → δ < 1 →
      (θ' < (j : ℝ) - m + if m = 1 then δ ^ 2 / ((m : ℝ) + j) else δ / ((m : ℝ) + j)) →
      ∃ α : ℝ, 0 < α ∧ α < 1 ∧ θ' < (j : ℝ) - m + α ∧
        α < if m = 1 then δ ^ 2 / ((m : ℝ) + j) else δ / ((m : ℝ) + j) := by
    intro δ θ' hδ hδ1 hθ
    let γ : ℝ := if m = 1 then δ ^ 2 / ((m : ℝ) + j) else δ / ((m : ℝ) + j)
    have hγ : γ = if m = 1 then δ ^ 2 / ((m : ℝ) + j) else δ / ((m : ℝ) + j) := rfl
    have hγ0 : 0 < γ := by
      rw [hγ]; split_ifs <;> positivity
    have hγ1 : γ < 1 := by
      have h1 : δ / ((m : ℝ) + j) < 1 := (div_lt_one hp).2 (by linarith)
      have h2 : δ ^ 2 / ((m : ℝ) + j) < 1 := (div_lt_one hp).2 (by nlinarith)
      rw [hγ]; split_ifs <;> assumption
    obtain ⟨α, hα1, hα2⟩ : ∃ α, max 0 (θ' - (j - m)) < α ∧ α < γ :=
      exists_between (max_lt hγ0 (by linarith))
    have hα0 : 0 < α := (le_max_left _ _).trans_lt hα1
    have hαθ : θ' < (j : ℝ) - m + α := by linarith [(le_max_right 0 (θ' - ((j : ℝ) - m))).trans_lt hα1]
    exact ⟨α, hα0, hα2.trans hγ1, hαθ, hα2⟩
  by_cases hl : l ≤ m + 1
  · refine ⟨Fin j ⊕ Fin l, inferInstance, by simp, fun δ θ' s hδ hδ1 h0 hθ hs ↦ ?_⟩
    obtain ⟨α, hα0, hα1, hαθ, hα2⟩ := hchoice δ θ' hδ hδ1 hθ
    intro C Cσ K ω σ hC hCσ hK hω hbox hgr hσ1 hσK hσs hnull
    refine except_core (I := Fin j) (L := Fin l) (M := Fin m) 1 C Cσ δ α θ' one_pos hC hCσ
      (by simpa using hm) (by simpa using hmj) (by simpa using hl) hδ hδ1 hα0
      (by simpa only [Fintype.card_fin, dm] using hα2) h0 (by simpa [dm] using hαθ) hK ω hbox ?_ σ
      hσ1 hσK (fun A ↦ ?_) (by simpa [dm] using hnull)
    · simpa [dm] using hgr
    · have := (hσs A).mono hCσ hs.le
      simpa [dm] using this
  · obtain ⟨l₂, rfl⟩ : ∃ l₂, l = (m + 1) + l₂ := ⟨l - (m + 1), by omega⟩
    refine ⟨(Fin j ⊕ Fin (m + 1)) ⊕ Fin l₂, inferInstance, by simp [add_assoc],
      fun δ θ' s hδ hδ1 h0 hθ hs ↦ ?_⟩
    obtain ⟨α, hα0, hα1, hαθ, hα2⟩ := hchoice δ θ' hδ hδ1 hθ
    obtain ⟨θ, hθ1, hθ2⟩ := exists_between hαθ
    intro C Cσ K ω σ hC hCσ hK hω hbox hgr hσ1 hσK hσs hnull
    refine reduce (J := Fin j ⊕ Fin (m + 1)) (L := Fin l₂) (M := Fin m) 1 C Cσ θ' θ
      ((m : ℝ) + j + δ) s j one_pos hC hCσ h0 hθ1 ?_ (by linarith) hs ?_ (Nat.cast_nonneg _) hK ω
      hbox ?_ σ hσ1 hσK hσs hnull ?_
    · simp only [dm, Fintype.card_sum, Fintype.card_fin]; push_cast; linarith
    · simp only [dm, Fintype.card_sum, Fintype.card_fin]; push_cast; linarith
    · convert hgr using 2
      simp only [dm, Fintype.card_sum, Fintype.card_fin]; push_cast; ring
    · intro C₁ C₂ K' ω' σ' hC₁ hC₂ hK' hω' hbox' hgr' hσ1' hσK' hσs' hnull'
      refine except_core (I := Fin j) (L := Fin (m + 1)) (M := Fin m) 1 C₁ C₂ δ α θ one_pos hC₁ hC₂
        (by simpa using hm) (by simpa using hmj) (by simp) hδ hδ1 hα0
        (by simpa only [Fintype.card_fin, dm] using hα2) (h0.trans hθ1.le)
        (by simpa [dm] using hθ2) hK' ω' hbox' hgr' σ' hσ1' hσK' (fun A ↦ ?_)
        (by simpa [dm] using hnull')
      simpa [dm] using hσs' A

/-- Lebesgue measure on the unit box of matrices. -/
noncomputable abbrev boxVol (κ : Type) [Fintype κ] (m : ℕ) : Measure (Fin m → κ → ℝ) :=
  volume.restrict (closedBall 0 1)

theorem growth_boxVol (κ : Type) [Fintype κ] (m : ℕ) :
    Growth (boxVol κ m) ((m : ℝ) * dm κ) (2 ^ (m * Fintype.card κ)) := by
  intro X u hu _
  refine (Measure.restrict_apply_le _ _).trans ?_
  rw [volume_pi_closedBall _ hu.le]
  simp only [Real.volume_pi_closedBall _ hu.le, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [show ((m : ℝ) * dm κ) = ((m * Fintype.card κ : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast,
    ← mul_pow, ← pow_mul, mul_comm m]

theorem noTest_ae (m k j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (h : m ≤ j ∨ k ≤ 2 * j) :
    ∃ (κ : Type) (_ : Fintype κ), Fintype.card κ = k ∧ ∀ s : ℝ, (m : ℝ) + j < s →
      ∀ (Cσ : ℝ) (K : Set (κ ⊕ Fin m → ℝ)) (σ : Kernel (Fin m → κ → ℝ) (κ ⊕ Fin m → ℝ)), 0 ≤ Cσ →
        IsCompact K → (∀ A, σ A univ ≤ 1) → (∀ A, σ A Kᶜ = 0) → (∀ A, Growth (σ A) s Cσ) →
        (∀ᵐ A ∂boxVol κ m, ∀ᵐ x ∂σ A, x ∈ nullPts j K A) → ∀ᵐ A ∂boxVol κ m, σ A = 0 := by
  by_cases hmj : m ≤ j
  · obtain ⟨κ, hκ, hcard, hno'⟩ := noTest_except m k j hm hmj hjk
    refine ⟨κ, hκ, hcard, fun s hs ↦ ?_⟩
    obtain ⟨δ, hδ, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < min 1 (s - (m + j)) :=
      exists_between (lt_min one_pos (by linarith))
    have hmjR : (m : ℝ) ≤ j := by exact_mod_cast hmj
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hno := hno' δ 0 s hδ
      (hδ1.trans_le (min_le_left _ _)) le_rfl (by
        have : (0 : ℝ) < if m = 1 then δ ^ 2 / ((m : ℝ) + j) else δ / ((m : ℝ) + j) := by
          split_ifs <;> positivity
        linarith) (by linarith [hδ1.trans_le (min_le_right _ _)])
    intro Cσ K σ hCσ hK hσ1 hσK hσs hnull
    refine hno (2 ^ (m * Fintype.card κ)) Cσ K (boxVol κ m) σ (by positivity) hCσ hK
      ⟨by simpa using (isCompact_closedBall _ _).measure_lt_top⟩ ?_ ?_ hσ1 hσK hσs hnull
    · rw [Measure.restrict_apply isClosed_closedBall.measurableSet.compl, compl_inter_self,
        measure_empty]
    · rw [sub_zero]
      simpa [dm, hcard] using growth_boxVol κ m
  · have hk : k ≤ 2 * j := h.resolve_left hmj
    obtain ⟨l, rfl⟩ : ∃ l, k = j + l := ⟨k - j, by omega⟩
    refine ⟨Fin j ⊕ Fin l, inferInstance, by simp, fun s hs Cσ K σ hCσ hK hσ1 hσK hσs hnull ↦ ?_⟩
    exact small_core (I := Fin j) (L := Fin l) (M := Fin m) 1 s Cσ one_pos hCσ (by simpa using hj)
      (by simp only [Fintype.card_fin]; omega) (by simpa [dm] using hs) hK σ hσ1 hσK hσs
      (by simpa [dm] using hnull)

end NullSec
