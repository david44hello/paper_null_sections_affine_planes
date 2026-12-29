-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Core

/-!
# The relation between points and null sections is Borel

A compact section is null if and only if it has open covers with arbitrarily small sums.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

private def HasSmallOpenCover {E : Type*} [MetricSpace E]
    (d : ℝ) (r : ℝ≥0∞) (s : Set E) : Prop :=
  ∃ t : ℕ → Set E, (∀ n, IsOpen (t n)) ∧ s ⊆ ⋃ n, t n ∧
    (∀ n, ediam (t n) < r) ∧ (∑' n, ediam (t n) ^ d) < r

private lemma hausdorff_zero_iff_small_covers {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (d : ℝ) (hd : 0 < d) (s : Set E) :
    μH[d] s = 0 ↔
      ∀ r : ℝ≥0∞, 0 < r → ∃ t : ℕ → Set E, s ⊆ ⋃ n, t n ∧
        (∀ n, ediam (t n) < r) ∧ (∑' n, ediam (t n) ^ d) < r := by
  have hcost (u : Set E) :
      (⨆ _ : u.Nonempty, ediam u ^ d) = ediam u ^ d := by
    rcases u.eq_empty_or_nonempty with rfl | hu
    · simp [ENNReal.zero_rpow_of_pos hd]
    · simp [hu]
  rw [Measure.hausdorffMeasure_apply]
  all_goals first | exact hd | exact hd.le | exact hd.ne' | skip
  try simp only [hcost]
  constructor
  · intro h r hr
    obtain ⟨a, ha, har⟩ := exists_between hr
    have H := (iSup_le_iff.mp (iSup_le_iff.mp h.le a) ha).trans_lt hr
    simp only [iInf_lt_iff] at H
    obtain ⟨t, hcov, hdiam, hsum⟩ := H
    refine ⟨t, hcov, fun n => ?_, hsum⟩
    first
    | exact lt_of_le_of_lt (hdiam n) har
    | exact lt_trans (hdiam n) har
  · intro h
    refine le_antisymm ?_ bot_le
    refine iSup_le fun r => iSup_le fun hr => ?_
    by_contra! hpos
    obtain ⟨t, hcov, hdiam, hsum⟩ := h _ (lt_min hr hpos)
    have hsmall (n : ℕ) : ediam (t n) < r :=
      (hdiam n).trans_le (min_le_left _ _)
    have hlt := hsum.trans_le (min_le_right _ _)
    refine (not_le.mpr hlt) (iInf_le_of_le t (iInf_le_of_le hcov ?_))
    first
    | exact iInf_le_of_le (fun n => (hsmall n).le) le_rfl
    | exact iInf_le_of_le hsmall le_rfl

-- An open enlargement can have arbitrarily small additional cost.
private lemma exists_open_enlargement {E : Type*} [MetricSpace E]
    {d : ℝ} (hd : 0 < d) (s : Set E) {r η : ℝ≥0∞}
    (hr : ediam s < r) (hη : 0 < η) :
    ∃ u : Set E, IsOpen u ∧ s ⊆ u ∧ ediam u < r ∧
      ediam u ^ d ≤ ediam s ^ d + η := by
  let g : ℝ → ℝ≥0∞ := fun a =>
    ENNReal.ofReal a + ediam s + ENNReal.ofReal a
  have hg : Continuous g := by
    exact (ENNReal.continuous_ofReal.add continuous_const).add ENNReal.continuous_ofReal
  have hg0 : g 0 = ediam s := by simp [g]
  have h₁ : ∀ᶠ a in 𝓝 (0 : ℝ), g a < r :=
    (hg.tendsto 0).eventually (gt_mem_nhds (show g 0 < r by rwa [hg0]))
  have h₂ : ∀ᶠ a in 𝓝 (0 : ℝ), g a ^ d ≤ ediam s ^ d + η := by
    by_cases ht : ediam s ^ d = ⊤
    · simp [ht]
    have hp : Continuous (fun a => g a ^ d) := by fun_prop
    have hlt : g 0 ^ d < ediam s ^ d + η := by
      rw [hg0]
      simpa only [add_zero] using (ENNReal.add_lt_add_iff_left ht).2 hη
    exact ((hp.tendsto 0).eventually (gt_mem_nhds hlt)).mono fun _ h => h.le
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a, ha, har, hac⟩ :=
    (hpos.and ((h₁.and h₂).filter_mono nhdsWithin_le_nhds)).exists
  let u : Set E := ⋃ x ∈ s, ball x a
  have hu : IsOpen u := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have hsu : s ⊆ u := by
    intro x hx
    exact mem_iUnion₂.mpr ⟨x, hx, mem_ball_self ha⟩
  have hdiam : ediam u ≤ g a := by
    refine ediam_le fun x hx y hy => ?_
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
    obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.mp hy
    have hx' : edist x v ≤ ENNReal.ofReal a := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (mem_ball.mp hxv).le
    have hy' : edist w y ≤ ENNReal.ofReal a := by
      rw [edist_comm, edist_dist]
      exact ENNReal.ofReal_le_ofReal (mem_ball.mp hyw).le
    calc
      edist x y ≤ edist x w + edist w y := edist_triangle _ _ _
      _ ≤ edist x v + edist v w + edist w y :=
        add_le_add (edist_triangle _ _ _) le_rfl
      _ ≤ g a := add_le_add (add_le_add hx' (edist_le_ediam_of_mem hv hw)) hy'
  exact ⟨u, hu, hsu, hdiam.trans_lt har, (ENNReal.rpow_le_rpow hdiam hd.le).trans hac⟩

private lemma small_open_cover_of_null {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {d : ℝ} (hd : 0 < d)
    {s : Set E} (hs : μH[d] s = 0) {r : ℝ≥0∞} (hr : 0 < r) :
    HasSmallOpenCover d r s := by
  obtain ⟨b, hb, hbr⟩ := exists_between hr
  have half_pos (x : ℝ≥0∞) (hx : 0 < x) : 0 < x / 2 := by
    apply pos_iff_ne_zero.mpr
    intro h
    have heq := ENNReal.add_halves x
    rw [h, zero_add] at heq
    exact hx.ne heq
  have hb₂ : 0 < b / 2 := half_pos b hb
  obtain ⟨t, hcov, hdiam, hsum⟩ :=
    (hausdorff_zero_iff_small_covers d hd s).mp hs (b / 2) hb₂
  let e : ℕ → ℝ≥0∞ := fun n => b / 2 / 2 * (2⁻¹ : ℝ≥0∞) ^ n
  have hinv : 0 < (2⁻¹ : ℝ≥0∞) := by
    simpa only [one_div] using half_pos 1 zero_lt_one
  have he (n : ℕ) : 0 < e n := by
    unfold e
    exact pos_iff_ne_zero.mpr
      (mul_ne_zero (half_pos _ hb₂).ne' (pow_ne_zero n hinv.ne'))
  have hes : (∑' n, e n) = b / 2 := by
    have hgeo : (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n) = 2 := by
      simpa only [one_div] using ENNReal.tsum_geometric_two
    unfold e
    rw [ENNReal.tsum_mul_left, hgeo, mul_two, ENNReal.add_halves]
  choose u hu htu hdu hcu using
    fun n => exists_open_enlargement hd (t n) (hdiam n) (he n)
  have hb₂r : b / 2 < r := by
    calc
      b / 2 ≤ b / 2 + b / 2 := le_add_of_nonneg_right bot_le
      _ = b := ENNReal.add_halves _
      _ < r := hbr
  refine ⟨u, hu, hcov.trans (iUnion_mono htu), fun n => (hdu n).trans hb₂r, ?_⟩
  calc
    (∑' n, ediam (u n) ^ d) ≤ ∑' n, (ediam (t n) ^ d + e n) :=
      ENNReal.tsum_le_tsum hcu
    _ = (∑' n, ediam (t n) ^ d) + b / 2 := by rw [ENNReal.tsum_add, hes]
    _ ≤ b / 2 + b / 2 := add_le_add hsum.le le_rfl
    _ = b := ENNReal.add_halves _
    _ < r := hbr

private lemma exists_small_scales :
    ∃ r : ℕ → ℝ≥0∞, (∀ n, 0 < r n) ∧
      ∀ a : ℝ≥0∞, 0 < a → ∃ n, r n < a := by
  refine ⟨fun n => ENNReal.ofReal (1 / ((n : ℝ) + 1)),
    fun n => ENNReal.ofReal_pos.mpr (by positivity), ?_⟩
  intro a ha
  obtain ⟨b, hb, hba⟩ := exists_between ha
  have hbt : b ≠ ⊤ := (hba.trans_le le_top).ne
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hb.ne' hbt)
  refine ⟨n, ?_⟩
  calc
    ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ENNReal.ofReal b.toReal :=
      ENNReal.ofReal_le_ofReal hn.le
    _ = b := ENNReal.ofReal_toReal hbt
    _ < a := hba

-- Project the closed set of witnesses outside the prescribed open set.
private lemma isOpen_section_subset {K U : Set (κ ⊕ M → ℝ)}
    (hK : IsCompact K) (hU : IsOpen U) :
    IsOpen {p : (M → κ → ℝ) × (κ ⊕ M → ℝ) |
      {z | z ∈ K ∧ PA p.1 z = PA p.1 p.2} ⊆ U} := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let C : Set (K × ((M → κ → ℝ) × (κ ⊕ M → ℝ))) :=
    {q | q.1.val ∉ U ∧ PA q.2.1 q.1.val = PA q.2.1 q.2.2}
  have hC : IsClosed C := by
    have hv : Continuous
        (fun q : K × ((M → κ → ℝ) × (κ ⊕ M → ℝ)) => q.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have hleft : Continuous
        (fun q : K × ((M → κ → ℝ) × (κ ⊕ M → ℝ)) => PA q.2.1 q.1.val) :=
      continuous_PA₂.comp (continuous_snd.fst.prodMk hv)
    have hright : Continuous
        (fun q : K × ((M → κ → ℝ) × (κ ⊕ M → ℝ)) => PA q.2.1 q.2.2) :=
      continuous_PA₂.comp continuous_snd
    exact (hU.isClosed_compl.preimage hv).inter (isClosed_eq hleft hright)
  have hproj : IsClosed (Prod.snd '' C) := isClosedMap_snd_of_compactSpace C hC
  have heq : {p : (M → κ → ℝ) × (κ ⊕ M → ℝ) |
      {z | z ∈ K ∧ PA p.1 z = PA p.1 p.2} ⊆ U} = (Prod.snd '' C)ᶜ := by
    ext p
    constructor
    · intro hp
      rintro ⟨⟨z, q⟩, hc, hq⟩
      change q = p at hq
      subst q
      exact hc.1 (hp ⟨z.property, hc.2⟩)
    · intro hp z hz
      by_contra hzu
      exact hp ⟨(⟨z, hz.1⟩, p), ⟨hzu, hz.2⟩, rfl⟩
  rw [heq]
  exact hproj.isOpen_compl

private lemma isOpen_section_small_cover {K : Set (κ ⊕ M → ℝ)}
    (hK : IsCompact K) (d : ℝ) (r : ℝ≥0∞) :
    IsOpen {p : (M → κ → ℝ) × (κ ⊕ M → ℝ) |
      HasSmallOpenCover d r {z | z ∈ K ∧ PA p.1 z = PA p.1 p.2}} := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  obtain ⟨t, ht, hcov, hdiam, hsum⟩ := hp
  refine Filter.mem_of_superset
    ((isOpen_section_subset hK (isOpen_iUnion ht)).mem_nhds ?_) ?_
  · exact hcov
  · intro q hq
    exact ⟨t, ht, hq, hdiam, hsum⟩

theorem measurableSet_null (d : ℝ) (hd : 0 < d) {K : Set (κ ⊕ M → ℝ)} (hK : IsCompact K) :
    MeasurableSet {p : (M → κ → ℝ) × (κ ⊕ M → ℝ) | p.2 ∈ nullPts d K p.1} := by
  obtain ⟨r, hr, hsmall⟩ := exists_small_scales
  let G : ℕ → Set ((M → κ → ℝ) × (κ ⊕ M → ℝ)) :=
    fun n => {p | HasSmallOpenCover d (r n)
      {z | z ∈ K ∧ PA p.1 z = PA p.1 p.2}}
  have hG (n : ℕ) : IsOpen (G n) := isOpen_section_small_cover hK d (r n)
  have heq : {p : (M → κ → ℝ) × (κ ⊕ M → ℝ) | p.2 ∈ nullPts d K p.1} =
      Prod.snd ⁻¹' K ∩ ⋂ n, G n := by
    ext p
    simp only [mem_setOf_eq, nullPts, mem_inter_iff, mem_preimage, mem_iInter]
    refine and_congr Iff.rfl ?_
    constructor
    · intro hz n
      exact small_open_cover_of_null hd hz (hr n)
    · intro hp
      apply (hausdorff_zero_iff_small_covers d hd _).mpr
      intro a ha
      obtain ⟨n, hn⟩ := hsmall a ha
      obtain ⟨t, _, hcov, hdiam, hsum⟩ := hp n
      exact ⟨t, hcov, fun i => (hdiam i).trans hn, hsum.trans hn⟩
  rw [heq]
  exact (hK.isClosed.measurableSet.preimage measurable_snd).inter
    (MeasurableSet.iInter fun n => (hG n).measurableSet)

end NullSec
