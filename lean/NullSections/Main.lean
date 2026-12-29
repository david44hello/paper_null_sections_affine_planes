-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.NoTest
public import NullSections.Coord
public import NullSections.Borel
public import NullSections.Select
public import NullSections.PointFirst

/-!
# The three theorems

Selection of test measures and transfer to the Grassmannian.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

/-- The Borel relation between matrices and points with null sections. -/
def nullRel (κ : Type) [Fintype κ] {m : ℕ} (j : ℕ) (K : Set (κ ⊕ Fin m → ℝ)) :
    Set ((Fin m → κ → ℝ) × (κ ⊕ Fin m → ℝ)) := {p | p.2 ∈ nullPts j K p.1}

theorem crd_nullSet {k m : ℕ} (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m))) (j : ℕ)
    (K : Set (E (k + m))) (A : Fin m → κ → ℝ) :
    crd e π 1 '' nullSet j K (planeOf e π A).1 = nullPts j (crd e π 1 '' K) A := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_nullSet_iff e π 1 one_ne_zero j K A x).1 hx
  · intro hz
    obtain ⟨x, hx, rfl⟩ := hz.1
    exact ⟨x, (mem_nullSet_iff e π 1 one_ne_zero j K A x).2 hz, rfl⟩

theorem dimH_nullSet {k m : ℕ} (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m))) (j : ℕ)
    (K : Set (E (k + m))) (A : Fin m → κ → ℝ) :
    dimH (nullSet j K (planeOf e π A).1) = dimH (nullPts j (crd e π 1 '' K) A) := by
  rw [← crd_nullSet, dimH_crd e π 1 one_ne_zero]

theorem growth_of_ball {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {ω : Measure X}
    {C s : ℝ} (h : ∀ x r, 0 < r → ω (closedBall x r) ≤ ENNReal.ofReal (C * r ^ s)) :
    Growth ω s C := fun x u hu _ ↦ h x u hu

theorem isFiniteMeasure_boxVol (κ : Type) [Fintype κ] (m : ℕ) : IsFiniteMeasure (boxVol κ m) :=
  ⟨by simpa using (isCompact_closedBall _ _).measure_lt_top⟩

/-- For almost every plane the points on null sections have dimension at most `m + j`. -/
theorem ae_dimH_le (m k j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) (h : m ≤ j ∨ k ≤ 2 * j)
    {K : Set (E (k + m))} (hK : IsCompact K) :
    ∀ᵐ V ∂grassmannian (k + m) k (Nat.le_add_right k m),
      dimH (nullSet j K V.1) ≤ ENNReal.ofReal ((m : ℝ) + j) := by
  obtain ⟨κ, hκ, hcard, hno⟩ := noTest_ae m k j hm hj hjk h
  let e : κ ≃ Fin k := Fintype.equivFinOfCardEq hcard
  refine ae_of_planeOf e {V | dimH (nullSet j K V.1) ≤ ENNReal.ofReal ((m : ℝ) + j)} fun π ↦ ?_
  have hK' : IsCompact (crd e π 1 '' K) := isCompact_crd e π 1 hK
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hb : (0 : ℝ) ≤ (m : ℝ) + j := by positivity
  have hR := measurableSet_null (κ := κ) (M := Fin m) j hjR hK'
  have hfin := isFiniteMeasure_boxVol κ m
  have hstep : ∀ s : ℚ, (m : ℝ) + j < s → ∀ C : ℕ,
      ∀ᵐ A ∂boxVol κ m, A ∉ good (nullRel κ j (crd e π 1 '' K)) s C := by
    intro s hs C
    obtain ⟨σ, hσ1, hσK, hσs, hσn, hσg⟩ := exists_kernel (Rl := nullRel κ j (crd e π 1 '' K))
      hR hK' (fun p hp ↦ hp.1) s (hb.trans_lt hs) C (boxVol κ m)
    have h0 := hno s hs C _ σ (Nat.cast_nonneg _) hK' hσ1 hσK (fun A ↦ growth_of_ball (hσs A)) hσn
    filter_upwards [h0, hσg] with A hA hA' hgood
    have h1 := hA' hgood
    rw [hA] at h1
    simp at h1
  have hall : ∀ᵐ A ∂boxVol κ m, ∀ s : ℚ, (m : ℝ) + j < s → ∀ C : ℕ,
      A ∉ good (nullRel κ j (crd e π 1 '' K)) s C := by
    refine ae_all_iff.2 fun s ↦ ?_
    by_cases hs : (m : ℝ) + j < s
    · filter_upwards [ae_all_iff.2 (hstep s hs)] with A hA _ using hA
    · exact ae_of_all _ fun A h ↦ absurd h hs
  filter_upwards [hall] with A hA
  change dimH (nullSet j K (planeOf e π A).1) ≤ _
  rw [dimH_nullSet]
  by_contra hcon
  obtain ⟨s, hs, C, hC⟩ := exists_good (Rl := nullRel κ j (crd e π 1 '' K)) hR _ hb (a := A)
    (not_le.1 hcon)
  exact hA s hs C hC

/-- A large analytic part of a set that is covered by the sets `good`. -/
theorem exists_large_good {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q]
    {Rl : Set (P × Q)} (hR : MeasurableSet Rl) {KQ : Set Q} (hKQ : IsCompact KQ)
    (hsub : ∀ p ∈ Rl, p.2 ∈ KQ) {F : Set P} (hF : IsClosed F) (b x : ℝ) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (h : ENNReal.ofReal x < dimH {a | a ∈ F ∧ ENNReal.ofReal b < dimH {q | (a, q) ∈ Rl}}) :
    ∃ s : ℚ, b < s ∧ ∃ C : ℕ, ∃ ω : Measure P, IsProbabilityMeasure ω ∧ ω Fᶜ = 0 ∧
      (∀ᵐ a ∂ω, a ∈ good Rl s C) ∧
      ∃ C₀ : ℕ, ∀ y r, 0 < r → ω (closedBall y r) ≤ ENNReal.ofReal (C₀ * r ^ x) := by
  have hcov : {a | a ∈ F ∧ ENNReal.ofReal b < dimH {q | (a, q) ∈ Rl}} ⊆
      ⋃ p : ℚ × ℕ, {a | a ∈ F ∧ b < p.1 ∧ a ∈ good Rl p.1 p.2} := by
    rintro a ⟨haF, ha⟩
    obtain ⟨s, hs, C, hC⟩ := exists_good hR b hb ha
    exact mem_iUnion.2 ⟨(s, C), haF, hs, hC⟩
  have h1 := h.trans_le (dimH_mono hcov)
  rw [dimH_iUnion, lt_iSup_iff] at h1
  obtain ⟨⟨s, C⟩, hsC⟩ := h1
  by_cases hs : b < s
  · have heq : {a | a ∈ F ∧ b < (s : ℝ) ∧ a ∈ good Rl s C} = ⋂ i : Bool,
        cond i F (good Rl s C) := by
      ext a; simp [hs, and_comm]
    have han : AnalyticSet {a | a ∈ F ∧ b < (s : ℝ) ∧ a ∈ good Rl s C} := by
      rw [heq]
      refine AnalyticSet.iInter fun i ↦ ?_
      cases i
      · exact analyticSet_good hR hKQ hsub s (hb.trans_lt hs) C
      · exact hF.measurableSet.analyticSet
    obtain ⟨ω, hω, hω0, C₀, hC₀⟩ := frostman_analytic han x hx hsC
    refine ⟨s, hs, C, ω, hω, measure_mono_null
      (t := {a | a ∈ F ∧ b < (s : ℝ) ∧ a ∈ good Rl s C}ᶜ) (compl_subset_compl.2 fun a h ↦ h.1) hω0, ?_, C₀, hC₀⟩
    exact measure_mono_null (t := {a | a ∈ F ∧ b < (s : ℝ) ∧ a ∈ good Rl s C}ᶜ)
      (compl_subset_compl.2 fun a h ↦ h.2.2) hω0
  · have : {a | a ∈ F ∧ b < (s : ℝ) ∧ a ∈ good Rl s C} = ∅ := by
      ext a; simp [hs]
    simp only [this, dimH_empty, not_lt_bot, not_lt_zero] at hsC

/-- The exceptional planes for the bound `m + j + δ`. -/
theorem dimH_except_le (m k j : ℕ) (hm : 1 ≤ m) (hmj : m ≤ j) (hjk : j < k) (δ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ < 1) {K : Set (E (k + m))} (hK : IsCompact K) :
    dimH {V : Gr (k + m) k | ENNReal.ofReal ((m : ℝ) + j + δ) < dimH (nullSet j K V.1)} ≤
      ENNReal.ofReal ((m : ℝ) * k - ((j : ℝ) - m) -
        if m = 1 then δ ^ 2 / ((m : ℝ) + j) else δ / ((m : ℝ) + j)) := by
  obtain ⟨κ, hκ, hcard, hno⟩ := noTest_except m k j hm hmj hjk
  let e : κ ≃ Fin k := Fintype.equivFinOfCardEq hcard
  refine dimH_le_of_planeOf e _ _ fun π ↦ ?_
  have hK' : IsCompact (crd e π 1 '' K) := isCompact_crd e π 1 hK
  have hj : 1 ≤ j := hm.trans hmj
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hR := measurableSet_null (κ := κ) (M := Fin m) j hjR hK'
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmjR : (m : ℝ) ≤ j := by exact_mod_cast hmj
  have hkR : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
  have hp : (0 : ℝ) < (m : ℝ) + j := by linarith
  generalize hγ : (if m = 1 then δ ^ 2 / ((m : ℝ) + j) else δ / ((m : ℝ) + j)) = γ
  have hγ0 : 0 < γ := by rw [← hγ]; split_ifs <;> positivity
  have hγ1 : γ < 1 := by
    have h1 : δ / ((m : ℝ) + j) < 1 := (div_lt_one hp).2 (by linarith)
    have h2 : δ ^ 2 / ((m : ℝ) + j) < 1 := (div_lt_one hp).2 (by nlinarith)
    rw [← hγ]; split_ifs <;> assumption
  have hpos : 0 < (m : ℝ) * k - ((j : ℝ) - m) - γ := by nlinarith
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨x', hx0', hx1', hx2'⟩ := ENNReal.lt_iff_exists_real_btwn.1 hcon
  have hx1 : (m : ℝ) * k - ((j : ℝ) - m) - γ < x' := (ENNReal.ofReal_lt_ofReal_iff'.1 hx1').1
  have hset : {A | A ∈ closedBall (0 : Fin m → κ → ℝ) 1 ∧ planeOf e π A ∈
      {V : Gr (k + m) k | ENNReal.ofReal ((m : ℝ) + j + δ) < dimH (nullSet j K V.1)}} =
      {A | A ∈ closedBall (0 : Fin m → κ → ℝ) 1 ∧ ENNReal.ofReal ((m : ℝ) + j + δ) <
        dimH {q | (A, q) ∈ nullRel κ j (crd e π 1 '' K)}} := by
    ext A
    refine and_congr_right fun _ ↦ ?_
    change _ < dimH (nullSet j K (planeOf e π A).1) ↔ _
    rw [dimH_nullSet]
    rfl
  rw [hset] at hx2'
  set x : ℝ := min x' ((m : ℝ) * k) with hx
  have hx1a : (m : ℝ) * k - ((j : ℝ) - m) - γ < x := lt_min hx1 (by linarith)
  have hx2 : ENNReal.ofReal x < _ := (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt hx2'
  obtain ⟨s, hs, C, ω, hω, hωF, hωg, C₀, hC₀⟩ := exists_large_good
    (Rl := nullRel κ j (crd e π 1 '' K)) hR hK' (fun p hp ↦ hp.1) isClosed_closedBall _ x
    (by positivity) (hpos.trans hx1a).le hx2
  have hs0 : (0 : ℝ) < s := lt_trans (by positivity) hs
  obtain ⟨σ, hσ1, hσK, hσs, hσn, hσg⟩ := exists_kernel (Rl := nullRel κ j (crd e π 1 '' K))
    hR hK' (fun p hp ↦ hp.1) s hs0 C ω
  have h0 := hno δ ((m : ℝ) * k - x) s hδ hδ1 (by linarith [min_le_right x' ((m : ℝ) * k)])
    (by rw [hγ]; linarith) hs C₀ C _ ω σ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hK' inferInstance
    hωF (by rw [sub_sub_cancel]; exact growth_of_ball hC₀) hσ1 hσK
    (fun A ↦ growth_of_ball (hσs A)) hσn
  obtain ⟨A, hA, hA', hAg⟩ := (h0.and (hσg.and hωg)).exists
  have h1 := hA' hAg
  rw [hA] at h1
  simp at h1

/-- The points with many null sections. -/
theorem dimH_points_le (m k j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) {K : Set (E (k + m))}
    (hK : IsCompact K) :
    dimH {x | x ∈ K ∧ ENNReal.ofReal ((m : ℝ) * k - j) <
      dimH {V : Gr (k + m) k | μH[j] (planeSection K V.1 x) = 0}} ≤
        ENNReal.ofReal ((m : ℝ) + j) := by
  obtain ⟨l, rfl⟩ : ∃ l, k = j + l := ⟨k - j, by omega⟩
  let κ := Fin j ⊕ Fin l
  let e : κ ≃ Fin (j + l) := finSumFinEquiv
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hcov : {x | x ∈ K ∧ ENNReal.ofReal ((m : ℝ) * (j + l : ℕ) - j) <
      dimH {V : Gr (j + l + m) (j + l) | μH[j] (planeSection K V.1 x) = 0}} ⊆
      ⋃ π : Equiv.Perm (Fin (j + l + m)), {x | x ∈ K ∧ ENNReal.ofReal ((m : ℝ) * (j + l : ℕ) - j) <
        dimH {A | A ∈ closedBall (0 : Fin m → κ → ℝ) 1 ∧
          x ∈ nullSet j K (planeOf e π A).1}} := by
    rintro x ⟨hxK, hx⟩
    by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
    refine (not_lt.2 (dimH_le_of_planeOf e _ _ fun π ↦ ?_)) hx
    refine (dimH_mono ?_).trans (hnot π hxK)
    rintro A ⟨hA, hA'⟩
    exact ⟨hA, hxK, hA'⟩
  refine (dimH_mono hcov).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun π ↦ ?_
  have hK' : IsCompact (crd e π 1 '' K) := isCompact_crd e π 1 hK
  have hR := measurableSet_null (κ := κ) (M := Fin m) j hjR hK'
  let Rl : Set ((κ ⊕ Fin m → ℝ) × (Fin m → κ → ℝ)) :=
    {p | p.2 ∈ closedBall 0 1 ∧ p.1 ∈ nullPts j (crd e π 1 '' K) p.2}
  have hRl : MeasurableSet Rl :=
    (isClosed_closedBall.measurableSet.preimage measurable_snd).inter (hR.preimage measurable_swap)
  rw [← dimH_crd e π 1 one_ne_zero]
  have himg : crd e π 1 '' {x | x ∈ K ∧ ENNReal.ofReal ((m : ℝ) * (j + l : ℕ) - j) <
      dimH {A | A ∈ closedBall (0 : Fin m → κ → ℝ) 1 ∧ x ∈ nullSet j K (planeOf e π A).1}} ⊆
      {z | z ∈ crd e π 1 '' K ∧ ENNReal.ofReal ((m : ℝ) * (j + l : ℕ) - j) <
        dimH {q | (z, q) ∈ Rl}} := by
    rintro _ ⟨x, ⟨hxK, hx⟩, rfl⟩
    refine ⟨mem_image_of_mem _ hxK, hx.trans_le (dimH_mono ?_)⟩
    rintro A ⟨hA, hA'⟩
    exact ⟨hA, (mem_nullSet_iff e π 1 one_ne_zero j K A x).1 hA'⟩
  refine (dimH_mono himg).trans ?_
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨s₀, hs₀0, hs₀1, hs₀2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hcon
  have hs₀ : (m : ℝ) + j < s₀ := (ENNReal.ofReal_lt_ofReal_iff'.1 hs₀1).1
  have hl1 : (1 : ℝ) ≤ l := by
    have : 1 ≤ l := by omega
    exact_mod_cast this
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hb : 0 ≤ (m : ℝ) * (j + l : ℕ) - j := by push_cast; nlinarith
  obtain ⟨s, hs, C, ρ, hρ, hρF, hρg, C₀, hC₀⟩ := exists_large_good (Rl := Rl) hRl
    (isCompact_closedBall (0 : Fin m → κ → ℝ) 1) (fun p hp ↦ hp.1) hK'.isClosed _ s₀ hb hs₀0 hs₀2
  have hs0 : (0 : ℝ) < s := hb.trans_lt hs
  obtain ⟨ω, hω1, hωK, hωs, hωn, hωg⟩ := exists_kernel (Rl := Rl) hRl
    (isCompact_closedBall (0 : Fin m → κ → ℝ) 1) (fun p hp ↦ hp.1) s hs0 C ρ
  have hcore := point_core (I := Fin j) (L := Fin l) (M := Fin m) 1 C
    ((m : ℝ) * (j + l : ℕ) - min (s : ℝ) ((m : ℝ) * (j + l : ℕ))) s₀ C₀ one_pos (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by linarith [min_le_right (s : ℝ) ((m : ℝ) * (j + l : ℕ))]) (by
      have : (m : ℝ) * (j + l : ℕ) - j < min (s : ℝ) ((m : ℝ) * (j + l : ℕ)) :=
        lt_min hs (by linarith)
      simp only [dm, Fintype.card_fin]; linarith) (by simp only [dm, Fintype.card_fin]; linarith)
    hK' ρ hρF (growth_of_ball hC₀) ω hωK (fun z ↦ by
      have h := (growth_of_ball (hωs z)).mono (Nat.cast_nonneg _)
        (min_le_left (s : ℝ) ((m : ℝ) * (j + l : ℕ)))
      convert h using 2
      simp only [dm, Fintype.card_sum, Fintype.card_fin]; push_cast; ring) (by
      filter_upwards [hωn] with z hz
      filter_upwards [hz] with A hA
      simpa [dm] using hA.2)
  obtain ⟨z, hz, hz', hzg⟩ := (hcore.and (hωg.and hρg)).exists
  have h1 := hz' hzg
  rw [hz] at h1
  simp at h1

end NullSec
