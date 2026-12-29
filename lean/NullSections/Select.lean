-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Core
public import NullSections.External.Tree
public import PaperLib.MeasureTheory.Geometric.FrostmanLemma

/-!
# Frostman measures on the sections of a Borel relation

If many sections are large, there is a measurable family of measures on them with a common ball bound.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {P Q : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q]

private theorem euclidean_frostman_mass {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : AnalyticSet S)
    (s : ℝ) (hs : 0 ≤ s) (h : 0 < μH[s] S) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin n)), μ univ ≠ 0 ∧ μ univ ≠ ∞ ∧
      μ Sᶜ = 0 ∧ ∃ A : ℝ, ∀ x r, 0 < r →
        μ (closedBall x r) ≤ ENNReal.ofReal (A * r ^ s) := by
  obtain ⟨μ, C, hfin, hcompl, hpos, hF⟩ :=
    exists_frostmanMeasure_of_analyticSet hs hS h
  letI : IsFiniteMeasure μ := hfin
  have h₀ : μ univ ≠ 0 :=
    (hpos.trans_le (measure_mono (subset_univ S))).ne'
  have hC : C ≠ ∞ := hF.const_ne_top
  refine ⟨μ, h₀, measure_ne_top μ univ, hcompl, C.toReal, ?_⟩
  intro x r hr
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC]
  simpa only [ENNReal.ofReal_rpow_of_nonneg hr.le hs] using
    hF.measure_closedBall_le_of_top x hr.le

private theorem normalize_frostman {S : Set Q} (s : ℝ) (μ : Measure Q)
    (h₀ : μ univ ≠ 0) (hfin : μ univ ≠ ∞) (hS : μ Sᶜ = 0)
    (A : ℝ) (hA : ∀ x r, 0 < r →
      μ (closedBall x r) ≤ ENNReal.ofReal (A * r ^ s)) :
    ∃ ν : Measure Q, IsProbabilityMeasure ν ∧ ν Sᶜ = 0 ∧
      ∃ C : ℕ, ∀ x r, 0 < r → ν (closedBall x r) ≤ ENNReal.ofReal (C * r ^ s) := by
  let a := (μ univ)⁻¹
  have ha : a ≠ ∞ := ENNReal.inv_ne_top.mpr h₀
  obtain ⟨C, hC⟩ := exists_nat_gt (a.toReal * A)
  refine ⟨a • μ, ⟨?_⟩, ?_, C, ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h₀ hfin
  · rw [Measure.smul_apply, hS, smul_zero]
  · intro x r hr
    rw [Measure.smul_apply, smul_eq_mul]
    calc
      a * μ (closedBall x r) ≤ a * ENNReal.ofReal (A * r ^ s) :=
        mul_le_mul_of_nonneg_left (hA x r hr) bot_le
      _ = ENNReal.ofReal (a.toReal * (A * r ^ s)) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha]
      _ ≤ ENNReal.ofReal (C * r ^ s) := by
        rw [← mul_assoc]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hC.le (Real.rpow_nonneg hr.le _))

/-- Frostman's lemma for analytic sets in a finite dimensional space. -/
theorem frostman_analytic {S : Set Q} (hS : AnalyticSet S) (s : ℝ) (hs : 0 ≤ s)
    (h : ENNReal.ofReal s < dimH S) :
    ∃ ν : Measure Q, IsProbabilityMeasure ν ∧ ν Sᶜ = 0 ∧
      ∃ C : ℕ, ∀ x r, 0 < r → ν (closedBall x r) ≤ ENNReal.ofReal (C * r ^ s) := by
  let e : Q ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ Q)) := by
    apply toEuclidean
  have hdim : ENNReal.ofReal s < dimH (e '' S) := by
    apply h.trans_le
    have hlip : LipschitzWith ‖e.symm.toContinuousLinearMap‖₊ e.symm := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm, ← map_sub, dist_eq_norm]
      exact e.symm.toContinuousLinearMap.le_opNorm _
    have hle : dimH (e.symm '' (e '' S)) ≤ dimH (e '' S) :=
      hlip.dimH_image_le _
    simpa [Set.image_image] using hle
  have hpos : 0 < μH[s] (e '' S) := by
    have hh := hausdorffMeasure_of_lt_dimH hdim
    rw [Real.coe_toNNReal _ hs] at hh
    rw [hh]
    exact ENNReal.zero_lt_top
  obtain ⟨μ, h₀, hfin, hμ, A, hA⟩ :=
    euclidean_frostman_mass (hS.image_of_continuous e.continuous) s hs hpos
  have he : MeasurableEmbedding e.symm :=
    e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hu : μ.map e.symm univ = μ univ := by
    rw [Measure.map_apply he.measurable MeasurableSet.univ, preimage_univ]
  have hsupp : μ.map e.symm Sᶜ = 0 := by
    rw [he.map_apply]
    refine measure_mono_null ?_ hμ
    intro y hy
    change e.symm y ∉ S at hy
    rintro ⟨z, hz, rfl⟩
    exact hy (by simpa using hz)
  let L := ‖e.toContinuousLinearMap‖ + 1
  have hL : 0 < L := by
    unfold L
    positivity
  refine normalize_frostman s (μ.map e.symm) (by rwa [hu]) (by rwa [hu])
    hsupp (A * L ^ s) ?_
  intro x r hr
  rw [he.map_apply]
  have hsub : e.symm ⁻¹' closedBall x r ⊆ closedBall (e x) (L * r) := by
    intro y hy
    change e.symm y ∈ closedBall x r at hy
    have hy' := mem_closedBall.mp hy
    apply mem_closedBall.mpr
    calc
      dist y (e x) = ‖e (e.symm y - x)‖ := by
        rw [map_sub, e.apply_symm_apply, dist_eq_norm]
      _ ≤ ‖e.toContinuousLinearMap‖ * ‖e.symm y - x‖ :=
        e.toContinuousLinearMap.le_opNorm _
      _ ≤ L * r := by
        rw [← dist_eq_norm]
        exact mul_le_mul (by unfold L; linarith) hy' dist_nonneg hL.le
  calc
    μ (e.symm ⁻¹' closedBall x r) ≤ μ (closedBall (e x) (L * r)) :=
      measure_mono hsub
    _ ≤ ENNReal.ofReal (A * (L * r) ^ s) := hA _ _ (mul_pos hL hr)
    _ = ENNReal.ofReal (A * L ^ s * r ^ s) := by
      rw [Real.mul_rpow hL.le hr.le, mul_assoc]

/-- The parameters whose section carries a probability measure with ball bound `C r^s`. -/
def good (Rl : Set (P × Q)) (s : ℝ) (C : ℕ) : Set P :=
  {a | ∃ ν : Measure Q, IsProbabilityMeasure ν ∧ ν {q | (a, q) ∈ Rl}ᶜ = 0 ∧
    ∀ x r, 0 < r → ν (closedBall x r) ≤ ENNReal.ofReal (C * r ^ s)}

private theorem ball_tests (d : ℕ → Q × ℝ) (hd : DenseRange d)
    (s : ℝ) (hs : 0 < s) (C : ℕ) (ν : Measure Q) :
    (∀ x r, 0 < r → ν (closedBall x r) ≤ ENNReal.ofReal (C * r ^ s)) ↔
      ∀ n, 0 < (d n).2 →
        ν (closedBall (d n).1 (d n).2) ≤ ENNReal.ofReal (C * (d n).2 ^ s) := by
  refine ⟨fun h n => h _ _, ?_⟩
  intro h x r hr
  by_contra! hbad
  let F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((C : ℝ) * t ^ s)
  have hc : Continuous F := by
    unfold F
    exact ENNReal.continuous_ofReal.comp
      (continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hs.le)))
  have htend : Tendsto F (𝓝[>] r) (𝓝 (F r)) :=
    hc.continuousAt.continuousWithinAt
  have hev : ∀ᶠ t in 𝓝[>] r, F t < ν (closedBall x r) :=
    htend (Iio_mem_nhds (show F r < ν (closedBall x r) from hbad))
  have hr' : ∀ᶠ t in 𝓝[>] r, t ∈ Ioi r := self_mem_nhdsWithin
  obtain ⟨t, hrt, ht⟩ := (Eventually.and hr' hev).exists
  let U : Set (Q × ℝ) := {p | dist x p.1 + r < p.2 ∧ p.2 < t}
  have hU : IsOpen U := by
    exact (isOpen_lt ((continuous_const.dist continuous_fst).add continuous_const)
      continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  have hne : U.Nonempty := by
    obtain ⟨u, hru, hut⟩ := exists_between (show r < t from hrt)
    exact ⟨(x, u), by simp [U, hru, hut]⟩
  obtain ⟨n, hn⟩ := hd.exists_mem_open hU hne
  have hn₁ : dist x (d n).1 + r < (d n).2 := hn.1
  have hn₂ : (d n).2 < t := hn.2
  have hnr : 0 < (d n).2 :=
    lt_trans (add_pos_of_nonneg_of_pos dist_nonneg hr) hn₁
  have hsub : closedBall x r ⊆ closedBall (d n).1 (d n).2 := by
    intro y hy
    apply mem_closedBall.mpr
    calc
      dist y (d n).1 ≤ dist y x + dist x (d n).1 := dist_triangle _ _ _
      _ ≤ r + dist x (d n).1 := add_le_add (mem_closedBall.mp hy) le_rfl
      _ ≤ (d n).2 := by rw [add_comm]; exact hn₁.le
  apply ht.not_ge
  calc
    ν (closedBall x r) ≤ ν (closedBall (d n).1 (d n).2) := measure_mono hsub
    _ ≤ ENNReal.ofReal (C * (d n).2 ^ s) := h n hnr
    _ ≤ F t := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnr.le hn₂.le hs.le)
        (Nat.cast_nonneg C))

open TopologicalSpace in
private theorem measurable_ball_bound {A : Type*} [MeasurableSpace A]
    (m : A → Measure Q) (hm : Measurable m)
    (s : ℝ) (hs : 0 < s) (C : ℕ) :
    MeasurableSet {a | ∀ x r, 0 < r →
      m a (closedBall x r) ≤ ENNReal.ofReal (C * r ^ s)} := by
  let d := denseSeq (Q × ℝ)
  have hd : DenseRange d := denseRange_denseSeq _
  have heq :
      {a | ∀ x r, 0 < r → m a (closedBall x r) ≤ ENNReal.ofReal (C * r ^ s)} =
        ⋂ n, ⋂ (_ : 0 < (d n).2),
          {a | m a (closedBall (d n).1 (d n).2) ≤ ENNReal.ofReal (C * (d n).2 ^ s)} := by
    ext a
    simp only [mem_setOf_eq, mem_iInter]
    exact ball_tests d hd s hs C (m a)
  rw [heq]
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_le
    ((Measure.measurable_coe measurableSet_closedBall).comp hm) measurable_const

private theorem measurable_probability_open {K : Set Q} (hK : IsCompact K)
    (U : Set K) (hU : IsOpen U) :
    @Measurable (ProbabilityMeasure K) ℝ≥0∞ (borel _) _
      (fun ν => (ν : Measure K) U) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : MeasurableSpace (ProbabilityMeasure K) := borel _
  letI : BorelSpace (ProbabilityMeasure K) := ⟨rfl⟩
  have hl : LowerSemicontinuous
      (fun ν : ProbabilityMeasure K => (ν : Measure K) U) := by
    intro ν r hr
    have hid : Tendsto (id : ProbabilityMeasure K → ProbabilityMeasure K)
        (𝓝 ν) (𝓝 ν) := tendsto_id
    have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hid hU
    exact eventually_lt_of_lt_liminf (hr.trans_le hlim)
  exact hl.measurable

private theorem compact_probability_facts {K : Set Q} (hK : IsCompact K) :
    AnalyticSet (univ : Set (ProbabilityMeasure K)) ∧
      @Measurable (ProbabilityMeasure K) (Measure K) (borel _) _
        (fun ν => (ν : Measure K)) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  constructor
  · letI : MetricSpace (ProbabilityMeasure K) :=
      TopologicalSpace.metrizableSpaceMetric _
    exact isOpen_univ.analyticSet
  · letI : MeasurableSpace (ProbabilityMeasure K) := borel _
    letI : BorelSpace (ProbabilityMeasure K) := ⟨rfl⟩
    apply Measure.measurable_of_measurable_coe
    intro U hU
    have hgen : (inferInstance : MeasurableSpace K) =
        MeasurableSpace.generateFrom {V : Set K | IsOpen V} := by
      change (inferInstance : MeasurableSpace K) = borel K
      exact BorelSpace.measurable_eq
    have hpi : IsPiSystem {V : Set K | IsOpen V} := by
      intro S hS T hT _
      change IsOpen S at hS
      change IsOpen T at hT
      change IsOpen (S ∩ T)
      exact hS.inter hT
    induction U, hU using MeasurableSpace.induction_on_inter hgen hpi with
    | empty => simp
    | basic U hU => exact measurable_probability_open hK U hU
    | compl U hU ih =>
      simp only [measure_compl hU (measure_ne_top _ _), measure_univ]
      exact measurable_const.sub ih
    | iUnion f hdis hf ih =>
      simp only [measure_iUnion hdis hf, ENNReal.tsum_eq_iSup_sum]
      apply Measurable.iSup
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert i t hi iht =>
        simp only [Finset.sum_insert hi]
        exact (ih i).add iht

private theorem compact_measure_codes {K : Set Q} (hK : IsCompact K)
    (k : Q) (hk : k ∈ K) :
    ∃ m : (ℕ → ℕ) → Measure Q, Measurable m ∧
      (∀ i, IsProbabilityMeasure (m i)) ∧
      ∀ ν : Measure Q, IsProbabilityMeasure ν → ν Kᶜ = 0 → ∃ i, m i = ν := by
  classical
  obtain ⟨ha, hm⟩ := compact_probability_facts hK
  rcases ha.eq_empty_or_exists_range with hempty | ⟨f, hf, hfr⟩
  · let ν : ProbabilityMeasure K := ⟨Measure.dirac ⟨k, hk⟩, inferInstance⟩
    have hn : (univ : Set (ProbabilityMeasure K)).Nonempty := ⟨ν, mem_univ _⟩
    exact (hn.ne_empty hempty).elim
  letI : MeasurableSpace (ProbabilityMeasure K) := borel _
  letI : BorelSpace (ProbabilityMeasure K) := ⟨rfl⟩
  let m : (ℕ → ℕ) → Measure Q :=
    fun i => Measure.map (Subtype.val : K → Q) (f i : Measure K)
  have hm' : Measurable m :=
    (Measure.measurable_map (Subtype.val : K → Q) measurable_subtype_coe).comp
      (hm.comp hf.measurable)
  refine ⟨m, hm', ?_, ?_⟩
  · intro i
    constructor
    change Measure.map (Subtype.val : K → Q) (f i : Measure K) univ = 1
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      preimage_univ, measure_univ]
  · intro ν hν hνK
    letI : IsProbabilityMeasure ν := hν
    let g : Q → Q := K.piecewise id (fun _ => k)
    have hg : Measurable g :=
      measurable_id.piecewise hK.measurableSet measurable_const
    have hgK (x : Q) : g x ∈ K := by
      by_cases hx : x ∈ K
      · simpa [g, Set.piecewise, hx] using hx
      · simpa [g, Set.piecewise, hx] using hk
    let r : Q → K := fun x => ⟨g x, hgK x⟩
    have hr : Measurable r := hg.subtype_mk
    have hp : IsProbabilityMeasure (ν.map r) := by
      constructor
      rw [Measure.map_apply hr MeasurableSet.univ, preimage_univ, measure_univ]
    let ρ : ProbabilityMeasure K := ⟨ν.map r, hp⟩
    have hρ : ρ ∈ Set.range f := by
      rw [hfr]
      exact mem_univ _
    obtain ⟨i, hi⟩ := hρ
    refine ⟨i, ?_⟩
    change Measure.map (Subtype.val : K → Q) (f i : Measure K) = ν
    rw [hi]
    change Measure.map (Subtype.val : K → Q) (ν.map r) = ν
    rw [Measure.map_map measurable_subtype_coe hr]
    have hae : ∀ᵐ x ∂ν, x ∈ K := ae_iff.mpr hνK
    have heq : (Subtype.val : K → Q) ∘ r =ᵐ[ν] id := by
      filter_upwards [hae] with x hx
      change g x = x
      simp [g, Set.piecewise, hx]
    simpa only [Measure.map_id] using Measure.map_congr heq

private theorem measurable_section_mass {A : Type*} [MeasurableSpace A]
    (m : A → Measure Q) (hm : Measurable m)
    (hp : ∀ a, IsProbabilityMeasure (m a))
    {T : Set (A × Q)} (hT : MeasurableSet T) :
    Measurable (fun a => m a (Prod.mk a ⁻¹' T)) := by
  let κ : Kernel A Q := ⟨m, hm⟩
  letI : IsMarkovKernel κ := ⟨hp⟩
  change Measurable (fun a => κ a (Prod.mk a ⁻¹' T))
  exact κ.measurable_kernel_prodMk_left hT

private def witnesses (Rl : Set (P × Q)) (s : ℝ) (C : ℕ)
    (m : (ℕ → ℕ) → Measure Q) : Set (P × (ℕ → ℕ)) :=
  {p | m p.2 {q | (p.1, q) ∈ Rl}ᶜ = 0 ∧
    ∀ x r, 0 < r → m p.2 (closedBall x r) ≤ ENNReal.ofReal (C * r ^ s)}

private theorem measurable_witnesses {Rl : Set (P × Q)} (hR : MeasurableSet Rl)
    (s : ℝ) (hs : 0 < s) (C : ℕ) (m : (ℕ → ℕ) → Measure Q)
    (hm : Measurable m) (hp : ∀ i, IsProbabilityMeasure (m i)) :
    MeasurableSet (witnesses Rl s C m) := by
  let T : Set ((P × (ℕ → ℕ)) × Q) :=
    (fun z => (z.1.1, z.2)) ⁻¹' Rlᶜ
  have hT : MeasurableSet T :=
    hR.compl.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hm' : Measurable (fun p : P × (ℕ → ℕ) => m p.2) :=
    hm.comp measurable_snd
  have hmass : Measurable
      (fun p : P × (ℕ → ℕ) => m p.2 {q | (p.1, q) ∈ Rl}ᶜ) :=
    measurable_section_mass (fun p : P × (ℕ → ℕ) => m p.2)
      hm' (fun p => hp p.2) hT
  exact (hmass (measurableSet_singleton 0)).inter
    (measurable_ball_bound _ hm' s hs C)

private theorem good_presentation {Rl : Set (P × Q)} (hR : MeasurableSet Rl)
    {KQ : Set Q} (hKQ : IsCompact KQ) (hsub : ∀ p ∈ Rl, p.2 ∈ KQ)
    (s : ℝ) (hs : 0 < s) (C : ℕ) :
    ∃ m : (ℕ → ℕ) → Measure Q, Measurable m ∧
      (∀ i, IsProbabilityMeasure (m i)) ∧
      MeasurableSet (witnesses Rl s C m) ∧
      good Rl s C = Prod.fst '' witnesses Rl s C m := by
  let K := insert (0 : Q) KQ
  have hK : IsCompact K := hKQ.insert _
  obtain ⟨m, hm, hp, hcover⟩ :=
    compact_measure_codes hK 0 (mem_insert _ _)
  refine ⟨m, hm, hp, measurable_witnesses hR s hs C m hm hp, ?_⟩
  ext a
  constructor
  · rintro ⟨ν, hν, hνR, hball⟩
    have hνK : ν Kᶜ = 0 := by
      refine measure_mono_null ?_ hνR
      intro q hq hmem
      exact hq (Set.mem_insert_of_mem _ (hsub (a, q) hmem))
    obtain ⟨i, hi⟩ := hcover ν hν hνK
    refine ⟨(a, i), ?_, rfl⟩
    change m i {q | (a, q) ∈ Rl}ᶜ = 0 ∧
      ∀ x r, 0 < r → m i (closedBall x r) ≤ ENNReal.ofReal (C * r ^ s)
    rw [hi]
    exact ⟨hνR, hball⟩
  · rintro ⟨⟨a, i⟩, hi, rfl⟩
    exact ⟨m i, hp i, hi.1, hi.2⟩

theorem analyticSet_good {Rl : Set (P × Q)} (hR : MeasurableSet Rl) {KQ : Set Q}
    (hKQ : IsCompact KQ) (hsub : ∀ p ∈ Rl, p.2 ∈ KQ) (s : ℝ) (hs : 0 < s) (C : ℕ) :
    AnalyticSet (good Rl s C) := by
  obtain ⟨m, _, _, hT, heq⟩ := good_presentation hR hKQ hsub s hs C
  rw [heq]
  exact hT.analyticSet.image_of_continuous continuous_fst

theorem exists_good {Rl : Set (P × Q)} (hR : MeasurableSet Rl) (b : ℝ) (hb : 0 ≤ b) {a : P}
    (ha : ENNReal.ofReal b < dimH {q | (a, q) ∈ Rl}) :
    ∃ s : ℚ, b < s ∧ ∃ C : ℕ, a ∈ good Rl s C := by
  obtain ⟨t, hbt, ht⟩ := exists_between ha
  have htfin : t ≠ ∞ := ne_of_lt (ht.trans_le le_top)
  have hbt' : b < t.toReal := by
    have h' := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top htfin).2 hbt
    rwa [ENNReal.toReal_ofReal hb] at h'
  obtain ⟨s, hbs, hst⟩ := exists_rat_btwn hbt'
  have hs : ENNReal.ofReal (s : ℝ) < dimH {q | (a, q) ∈ Rl} := by
    apply lt_of_le_of_lt _ ht
    calc
      ENNReal.ofReal (s : ℝ) ≤ ENNReal.ofReal t.toReal :=
        ENNReal.ofReal_le_ofReal hst.le
      _ = t := ENNReal.ofReal_toReal htfin
  have hsection : MeasurableSet {q | (a, q) ∈ Rl} :=
    hR.preimage (measurable_const.prodMk measurable_id)
  obtain ⟨ν, hν, hνR, C, hC⟩ :=
    frostman_analytic hsection.analyticSet s (hb.trans hbs.le) hs
  exact ⟨s, hbs, C, ν, hν, hνR, hC⟩

private theorem ae_hull_subset (ω : Measure P) [IsFiniteMeasure ω]
    {S T : Set P} (hsub : S ⊆ T) (hT : MeasurableSet T) :
    ∀ᵐ a ∂ω, a ∈ toMeasurable ω S → a ∈ T := by
  let U := toMeasurable ω S
  have hU : MeasurableSet U := measurableSet_toMeasurable _ _
  have hUS : ω U = ω S := by simp [U]
  have hST : S ⊆ U ∩ T :=
    fun _ hx => ⟨subset_toMeasurable ω S hx, hsub hx⟩
  have heq : ω (U ∩ T) = ω U := by
    apply le_antisymm (measure_mono inter_subset_left)
    exact hUS.le.trans (measure_mono hST)
  have hd : Disjoint (U ∩ T) (U \ T) :=
    Set.disjoint_left.mpr fun _ ha hb => hb.2 ha.2
  have hset : (U ∩ T) ∪ (U \ T) = U := by
    ext a
    by_cases ha : a ∈ T <;> simp [ha]
  have hnull : ω (U \ T) = 0 := by
    have hdiff : MeasurableSet (U \ T) := hU.inter hT.compl
    have h := measure_union (μ := ω) hd hdiff
    rw [hset, heq] at h
    have hr := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (measure_ne_top ω U) (measure_ne_top ω (U \ T))] at hr
    have hz : (ω (U \ T)).toReal = 0 := by linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top ω (U \ T)), hz, ENNReal.ofReal_zero]
  apply ae_iff.mpr
  refine measure_mono_null ?_ hnull
  intro a ha
  change ¬ (a ∈ U → a ∈ T) at ha
  constructor
  · by_contra hn
    exact ha fun h => (hn h).elim
  · exact fun ht => ha fun _ => ht

private def branchImage (f : (ℕ → ℕ) → P) (n : ℕ) (v : Fin n → ℕ) : Set P :=
  f '' {y | ∀ i : Fin n, y i.val = v i}

private theorem ae_branch_step (ω : Measure P) [IsFiniteMeasure ω]
    (f : (ℕ → ℕ) → P) (n : ℕ) (v : Fin n → ℕ) :
    ∀ᵐ a ∂ω, a ∈ toMeasurable ω (branchImage f n v) →
      a ∈ closure (branchImage f n v) ∧
      ∃ w : Fin (n + 1) → ℕ, (∀ i : Fin n, w i.castSucc = v i) ∧
        a ∈ toMeasurable ω (branchImage f (n + 1) w) := by
  let U : Set P :=
    ⋃ w : Fin (n + 1) → ℕ, ⋃ (_ : ∀ i : Fin n, w i.castSucc = v i),
      toMeasurable ω (branchImage f (n + 1) w)
  have hU : MeasurableSet U :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      measurableSet_toMeasurable _ _
  have hsub : branchImage f n v ⊆ closure (branchImage f n v) ∩ U := by
    intro a ha
    refine ⟨subset_closure ha, ?_⟩
    obtain ⟨y, hy, rfl⟩ := ha
    let w : Fin (n + 1) → ℕ := fun i => y i.val
    have hw : ∀ i : Fin n, w i.castSucc = v i := fun i => hy i
    refine mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hw, ?_⟩⟩
    apply subset_toMeasurable
    exact ⟨y, fun _ => rfl, rfl⟩
  have hae := ae_hull_subset ω hsub (isClosed_closure.measurableSet.inter hU)
  filter_upwards [hae] with a ha hv
  obtain ⟨hc, hu⟩ := ha hv
  obtain ⟨w, hw⟩ := mem_iUnion.mp hu
  obtain ⟨hext, hw'⟩ := mem_iUnion.mp hw
  exact ⟨hc, w, hext, hw'⟩

private theorem mem_range_of_branch (ω : Measure P)
    (f : (ℕ → ℕ) → P) (hf : Continuous f) (a : P)
    (ha : ∀ n (v : Fin n → ℕ), a ∈ toMeasurable ω (branchImage f n v) →
      a ∈ closure (branchImage f n v) ∧
      ∃ w : Fin (n + 1) → ℕ, (∀ i : Fin n, w i.castSucc = v i) ∧
        a ∈ toMeasurable ω (branchImage f (n + 1) w))
    (h₀ : a ∈ toMeasurable ω (Set.range f)) :
    a ∈ Set.range f := by
  classical
  let V (n : ℕ) := {v : Fin n → ℕ // a ∈ toMeasurable ω (branchImage f n v)}
  let v₀ : Fin 0 → ℕ := fun _ => 0
  have he : branchImage f 0 v₀ = Set.range f := by
    ext z
    constructor
    · rintro ⟨y, _, rfl⟩
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, fun i => Fin.elim0 i, rfl⟩
  have hstart : a ∈ toMeasurable ω (branchImage f 0 v₀) := by
    rwa [he]
  have hnext : ∀ n (v : V n), ∃ w : V (n + 1),
      ∀ i : Fin n, w.val i.castSucc = v.val i := by
    intro n v
    obtain ⟨w, hw, hw'⟩ := (ha n v.val v.property).2
    exact ⟨⟨w, hw'⟩, hw⟩
  choose step hstep using hnext
  let v : ∀ n, V n := Nat.rec (motive := V) ⟨v₀, hstart⟩ step
  have hv (n : ℕ) (i : Fin n) :
      (v (n + 1)).val i.castSucc = (v n).val i :=
    hstep n (v n) i
  let x : ℕ → ℕ := fun i => (v (i + 1)).val ⟨i, Nat.lt_succ_self i⟩
  have hx (i n : ℕ) (hi : i < n) : (v n).val ⟨i, hi⟩ = x i := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : i < n
      · exact (hv n ⟨i, h⟩).trans (ih h)
      · have hin : i = n := by omega
        subst n
        rfl
  refine ⟨x, ?_⟩
  by_contra hne
  have hpos : 0 < dist (f x) a := dist_pos.mpr hne
  let d := dist (f x) a / 2
  have hnear (n : ℕ) : ∃ y : ℕ → ℕ,
      (∀ i : Fin n, y i.val = (v n).val i) ∧ dist (f y) a < d := by
    have hc := (ha n (v n).val (v n).property).1
    obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp hc d (half_pos hpos)
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨y, hy, by simpa only [dist_comm] using hd⟩
  choose y hy hdy using hnear
  have hyx : Tendsto y atTop (𝓝 x) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    exact ((hy n ⟨i, hn⟩).trans (hx i n hn)).symm
  have ht : Tendsto (fun n => dist (f (y n)) a) atTop (𝓝 (dist (f x) a)) :=
    ((hf.tendsto x).comp hyx).dist tendsto_const_nhds
  have hle : dist (f x) a ≤ d :=
    le_of_tendsto ht (Eventually.of_forall fun n => (hdy n).le)
  exact (half_lt_self hpos).not_ge hle

private theorem analytic_null (ω : Measure P) [IsFiniteMeasure ω]
    {S : Set P} (hS : AnalyticSet S) : NullMeasurableSet S ω := by
  rcases hS.eq_empty_or_exists_range with h | ⟨f, hf, rfl⟩
  · rw [h]
    exact MeasurableSet.empty.nullMeasurableSet
  have hall : ∀ᵐ a ∂ω, ∀ n (v : Fin n → ℕ),
      a ∈ toMeasurable ω (branchImage f n v) →
      a ∈ closure (branchImage f n v) ∧
      ∃ w : Fin (n + 1) → ℕ, (∀ i : Fin n, w i.castSucc = v i) ∧
        a ∈ toMeasurable ω (branchImage f (n + 1) w) := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun v => ?_
    exact ae_branch_step ω f n v
  refine ⟨toMeasurable ω (Set.range f), measurableSet_toMeasurable _ _, ?_⟩
  filter_upwards [hall] with a ha
  exact ⟨fun h => subset_toMeasurable ω (Set.range f) h,
    mem_range_of_branch ω f hf a ha⟩

private theorem analytic_generated_null (ω : Measure P) [IsFiniteMeasure ω]
    {S : Set P} (hS : @MeasurableSet P (analyticMeasurableSpace P) S) :
    NullMeasurableSet S ω := by
  change MeasurableSpace.GenerateMeasurable {t : Set P | AnalyticSet t} S at hS
  induction hS with
  | basic t ht =>
    change AnalyticSet t at ht
    exact analytic_null ω ht
  | empty => exact MeasurableSet.empty.nullMeasurableSet
  | compl t _ ih => exact ih.compl
  | iUnion f _ ih => exact NullMeasurableSet.iUnion ih

private theorem ae_select {T : Set (P × (ℕ → ℕ))} (hT : MeasurableSet T)
    (ω : Measure P) [IsFiniteMeasure ω] :
    ∃ ψ : P → (ℕ → ℕ), Measurable ψ ∧
      ∀ᵐ a ∂ω, a ∈ Prod.fst '' T → (a, ψ a) ∈ T := by
  rcases T.eq_empty_or_nonempty with hempty | hne
  · refine ⟨fun _ => fun _ => 0, measurable_const, ?_⟩
    simp [hempty]
  obtain ⟨φ, hφ, hselect⟩ := jankov_von_neumann T hT.analyticSet hne
  have hnull : NullMeasurable φ ω := by
    intro t ht
    have ht' : @MeasurableSet _ (borel (ℕ → ℕ)) t := by
      rwa [← BorelSpace.measurable_eq]
    exact analytic_generated_null ω (hφ ht')
  have hm : AEMeasurable φ ω := hnull.aemeasurable
  refine ⟨hm.mk φ, hm.measurable_mk, ?_⟩
  filter_upwards [hm.ae_eq_mk] with a ha hmem
  rw [← ha]
  exact hselect a hmem

theorem exists_kernel {Rl : Set (P × Q)} (hR : MeasurableSet Rl) {KQ : Set Q}
    (hKQ : IsCompact KQ) (hsub : ∀ p ∈ Rl, p.2 ∈ KQ) (s : ℝ) (hs : 0 < s) (C : ℕ)
    (ω : Measure P) [IsFiniteMeasure ω] :
    ∃ σ : Kernel P Q, (∀ a, σ a univ ≤ 1) ∧ (∀ a, σ a KQᶜ = 0) ∧
      (∀ a x r, 0 < r → σ a (closedBall x r) ≤ ENNReal.ofReal (C * r ^ s)) ∧
      (∀ᵐ a ∂ω, ∀ᵐ x ∂σ a, (a, x) ∈ Rl) ∧ ∀ᵐ a ∂ω, a ∈ good Rl s C → σ a univ = 1 := by
  classical
  obtain ⟨m, hm, hp, hT, heq⟩ := good_presentation hR hKQ hsub s hs C
  obtain ⟨ψ, hψ, hselect⟩ := ae_select hT ω
  let B : Set P := {a | (a, ψ a) ∈ witnesses Rl s C m}
  have hB : MeasurableSet B := hT.preimage (measurable_id.prodMk hψ)
  let f : P → Measure Q := B.piecewise (m ∘ ψ) (fun _ => 0)
  have hf : Measurable f := (hm.comp hψ).piecewise hB measurable_const
  let σ : Kernel P Q := ⟨f, hf⟩
  have hon (a : P) (ha : a ∈ B) : σ a = m (ψ a) := by
    change f a = _
    simp [f, Set.piecewise, ha]
  have hoff (a : P) (ha : a ∉ B) : σ a = 0 := by
    change f a = _
    simp [f, Set.piecewise, ha]
  have hmass (a : P) (ha : a ∈ B) : σ a univ = 1 := by
    letI : IsProbabilityMeasure (m (ψ a)) := hp (ψ a)
    rw [hon a ha, measure_univ]
  have hsupp (a : P) : σ a {q | (a, q) ∈ Rl}ᶜ = 0 := by
    by_cases ha : a ∈ B
    · rw [hon a ha]
      exact ha.1
    · rw [hoff a ha]
      simp
  refine ⟨σ, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    by_cases ha : a ∈ B
    · exact (hmass a ha).le
    · simp [hoff a ha]
  · intro a
    refine measure_mono_null ?_ (hsupp a)
    intro q hq hmem
    exact hq (hsub (a, q) hmem)
  · intro a x r hr
    by_cases ha : a ∈ B
    · rw [hon a ha]
      exact ha.2 x r hr
    · simp [hoff a ha]
  · exact Eventually.of_forall fun a => ae_iff.mpr (hsupp a)
  · filter_upwards [hselect] with a ha hgood
    apply hmass a
    apply ha
    rwa [← heq]

end NullSec
