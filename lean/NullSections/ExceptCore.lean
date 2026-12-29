-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Translate
public import NullSections.Zero
public import NullSections.Exponent

/-!
# Exceptional matrices, small codimension

The exponent of the projections and the translation theorem contradict each other.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

private lemma choose_exponents (δ α θ' : ℝ)
    (hM : 1 ≤ Fintype.card M) (hMI : Fintype.card M ≤ Fintype.card I)
    (hL : Fintype.card L ≤ Fintype.card M + 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hα : 0 < α)
    (hαγ : α < if Fintype.card M = 1 then δ ^ 2 / (dm M + dm I) else δ / (dm M + dm I))
    (hθ : θ' < dm I - dm M + α) :
    α < δ ∧ ∃ τ : ℝ, 0 < τ ∧
      α < τ * (1 - (dm M + dm I - α) / (dm M + dm I + δ)) ∧
      dm ((I ⊕ L) ⊕ M) + τ < 2 * (dm M + dm I + δ) - θ' ∧
      dm ((I ⊕ L) ⊕ M) + τ < dm M + dm I + δ + dm M + 2 := by
  have hm : 1 ≤ dm M := by exact_mod_cast hM
  have hj : dm M ≤ dm I := by exact_mod_cast hMI
  have hl : dm L ≤ dm M + 1 := by exact_mod_cast hL
  have hn : dm ((I ⊕ L) ⊕ M) = dm I + dm L + dm M := by simp [dm]
  have hp : 0 < dm M + dm I := by linarith
  have hs : 0 < dm M + dm I + δ := by linarith
  have he : 1 - (dm M + dm I - α) / (dm M + dm I + δ) =
      (δ + α) / (dm M + dm I + δ) := by
    field_simp
    <;> ring
  have ha : α * (dm M + dm I) < δ := by
    split at hαγ
    · have h := (lt_div_iff₀ hp).mp hαγ
      nlinarith
    · exact (lt_div_iff₀ hp).mp hαγ
  have had : α < δ := by
    nlinarith [mul_nonneg hα.le (show 0 ≤ dm M + dm I - 1 by linarith)]
  refine ⟨had, ?_⟩
  rw [hn, he]
  by_cases h : Fintype.card M = 1
  · rw [if_pos h] at hαγ
    have ha2 := (lt_div_iff₀ hp).mp hαγ
    refine ⟨δ, hδ, ?_, ?_, ?_⟩
    · rw [← mul_div_assoc, lt_div_iff₀ hs]
      nlinarith
    · linarith
    · linarith
  · have hm2 : 2 ≤ dm M := by
      have : 2 ≤ Fintype.card M := by omega
      exact_mod_cast this
    refine ⟨1, by norm_num, ?_, ?_, ?_⟩
    · rw [one_mul, lt_div_iff₀ hs]
      nlinarith [mul_lt_mul_of_pos_left hδ1 hα]
    · linarith
    · linarith

private lemma bind_value {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ω : Measure X) (σ : Kernel X Y) {S : Set Y} (hS : MeasurableSet S) :
    (ω.bind σ) S = ∫⁻ a, σ a S ∂ω := by
  rw [Measure.bind_apply] <;>
    first | exact hS | exact σ.measurable.aemeasurable | exact σ.measurable

private lemma bind_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ω : Measure X) (σ : Kernel X Y) {S : Set Y} (hS : MeasurableSet S)
    (q : ℝ≥0∞) (h : ∀ a, σ a S ≤ q) :
    (ω.bind σ) S ≤ q * ω univ := by
  rw [bind_value ω σ hS]
  calc
    _ ≤ ∫⁻ _a, q ∂ω := lintegral_mono h
    _ = _ := lintegral_const q

private lemma bind_null {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ω : Measure X) (σ : Kernel X Y) {S : Set Y} (hS : MeasurableSet S)
    (h : ∀ a, σ a S = 0) :
    (ω.bind σ) S = 0 := by
  apply bot_unique
  simpa using bind_bound ω σ hS 0 (fun a ↦ (h a).le)

private lemma finite_bind {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ω : Measure X) [IsFiniteMeasure ω] (σ : Kernel X Y)
    (hσ1 : ∀ a, σ a univ ≤ 1) : IsFiniteMeasure (ω.bind σ) := by
  constructor
  have h := bind_bound ω σ MeasurableSet.univ 1 hσ1
  rw [one_mul] at h
  exact h.trans_lt (measure_lt_top ω univ)

private lemma growth_bind {X Y : Type*} [MeasurableSpace X] [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (ω : Measure X) [IsFiniteMeasure ω]
    (σ : Kernel X Y) (s C : ℝ) (hC : 0 ≤ C)
    (h : ∀ a, Growth (σ a) s C) :
    Growth (ω.bind σ) s (C * (ω univ).toReal) := by
  intro x u hu hu1
  refine (bind_bound ω σ measurableSet_closedBall (ENNReal.ofReal (C * u ^ s))
    (fun a ↦ h a x u hu hu1)).trans ?_
  rw [show C * (ω univ).toReal * u ^ s = C * u ^ s * (ω univ).toReal by ring,
    ENNReal.ofReal_mul (show 0 ≤ C * u ^ s by positivity),
    ENNReal.ofReal_toReal (measure_ne_top ω univ)]

private lemma ae_sections_of_bind {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ω : Measure X) (σ : Kernel X Y) {p : Y → Prop}
    (h : ∀ᵐ y ∂(ω.bind σ), p y) :
    ∀ᵐ a ∂ω, ∀ᵐ y ∂σ a, p y := by
  let S := {y | ¬p y}
  let T := toMeasurable (ω.bind σ) S
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hz : (ω.bind σ) T = 0 := by
    rw [show T = toMeasurable (ω.bind σ) S from rfl, measure_toMeasurable]
    exact ae_iff.mp h
  rw [bind_value ω σ hT] at hz
  have ha := (lintegral_eq_zero_iff (σ.measurable_coe hT)).mp hz
  filter_upwards [ha] with a h₀
  apply ae_iff.mpr
  exact measure_mono_null (subset_toMeasurable (ω.bind σ) S) h₀

private lemma cube_lower (R η : ℝ) (hη : 0 < η)
    (ν : Measure (ι → ℝ)) [IsFiniteMeasure ν] (hR : ν (closedBall 0 R)ᶜ = 0) :
    ∀ᵐ x ∂ν, ∀ᶠ N : ℕ in atTop,
      ENNReal.ofReal ((2 : ℝ) ^ (-((dm ι + η) * N))) ≤ ν (cube N x) := by
  obtain ⟨C, hC, hlight⟩ := light_cubes (ι := ι) R
  let E : ℕ → Set (ι → ℝ) := fun N ↦
    {x | ν (cube N x) < ENNReal.ofReal ((2 : ℝ) ^ (-((dm ι + η) * N)))}
  let q : ℝ := (2 : ℝ) ^ (-η)
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q < 1 := by
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hb : ∀ N : ℕ, ν (E N) ≤ ENNReal.ofReal (C * q ^ N) := by
    intro N
    refine ((hlight ν ν inferInstance le_rfl N
      (ENNReal.ofReal ((2 : ℝ) ^ (-((dm ι + η) * N))))).2 hR).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    unfold q
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    apply le_of_eq
    congr 3
    <;> ring
  have hsum : Summable (fun N : ℕ ↦ C * q ^ N) :=
    (summable_geometric_of_lt_one hq.le hq1).mul_left C
  have hfin : (∑' N, ν (E N)) ≠ ∞ := by
    apply ne_of_lt
    refine (ENNReal.tsum_le_tsum hb).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun N ↦ by positivity) hsum]
    exact ENNReal.ofReal_lt_top
  have hbc : ∀ᵐ x ∂ν, ∀ᶠ N in atTop, x ∉ E N := ae_eventually_notMem hfin
  filter_upwards [hbc] with x hx
  filter_upwards [hx] with N hN
  exact le_of_not_gt hN

private lemma remove_factor {a c : ℝ} {p : ℝ≥0∞} (ha : 0 < a)
    (h : ENNReal.ofReal a * p ≤ ENNReal.ofReal c) :
    p ≤ ENNReal.ofReal (a⁻¹ * c) := by
  calc
    p = ENNReal.ofReal a⁻¹ * (ENNReal.ofReal a * p) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ ha.ne',
        ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal a⁻¹ * ENNReal.ofReal c := by gcongr
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

private lemma projected_exponent (b C Cσ s θ' τ R : ℝ)
    (hb : 0 < b) (hC : 0 ≤ C) (hCσ : 0 ≤ Cσ) (h0 : 0 ≤ θ')
    (h2 : θ' < dm I) (hs : 2 * dm M + θ' < s)
    (hsp : dm I + dm M < s) (ha : dm M + θ' < dm I + 1)
    (ht1 : dm ((I ⊕ L) ⊕ M) + τ < 2 * s - θ')
    (ht2 : dm ((I ⊕ L) ⊕ M) + τ < s + dm M + 2)
    {K : Set ((I ⊕ L) ⊕ M → ℝ)} (hK : IsCompact K)
    (hKR : K ⊆ closedBall 0 R)
    (ω : Measure (M → I ⊕ L → ℝ)) [IsFiniteMeasure ω]
    (hbox : ω (closedBall 0 b)ᶜ = 0)
    (hgr : Growth ω (dm M * dm (I ⊕ L) - θ') C)
    (σ : Kernel (M → I ⊕ L → ℝ) ((I ⊕ L) ⊕ M → ℝ))
    (hσ1 : ∀ A, σ A univ ≤ 1) (hσK : ∀ A, σ A Kᶜ = 0)
    (hσs : ∀ A, Growth (σ A) s Cσ)
    (hnull : ∀ᵐ A ∂ω, ∀ᵐ x ∂σ A, x ∈ nullPts (dm I) K A) :
    ∀ᵐ A ∂ω, ∀ᵐ x ∂σ A, ∀ᶠ N : ℕ in atTop,
      (σ A).map (PA A) (cube N (PA A x)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(τ * N))) := by
  have hσR : ∀ A, σ A (closedBall 0 R)ᶜ = 0 :=
    fun A ↦ measure_mono_null (compl_subset_compl.mpr hKR) (hσK A)
  have hνK := bind_null ω σ hK.isClosed.measurableSet.compl hσK
  have hνR := bind_null ω σ measurableSet_closedBall.compl hσR
  have hνs := growth_bind ω σ s Cσ hCσ hσs
  letI : IsFiniteMeasure (ω.bind σ) := finite_bind ω σ hσ1
  have hZ : ∀ ρ : Measure ((I ⊕ L) ⊕ M → ℝ), IsFiniteMeasure ρ → ρ ≤ ω.bind σ →
      ∀ᵐ A ∂ω, Tendsto (fun N : ℕ ↦ pair N A (σ A) ρ) atTop (𝓝 0) := by
    intro ρ hρ hle
    have hρK : ρ Kᶜ = 0 := bot_unique ((hle Kᶜ).trans hνK.le)
    have hρs : Growth ρ s (Cσ * (ω univ).toReal) := by
      intro x u hu hu1
      exact (hle _).trans (hνs x u hu hu1)
    exact pair_tendsto_zero b C θ' s (Cσ * (ω univ).toReal) hb hC
      (by positivity) h0 h2 hs hsp ha hK ω hbox hgr σ hσ1 hσK hnull ρ hρK hρs
  have hk : θ' < dm (I ⊕ L) := by
    have he : dm (I ⊕ L) = dm I + dm L := by simp [dm]
    rw [he]
    exact h2.trans_le (le_add_of_nonneg_right (by positivity))
  obtain ⟨β, hβ, hβ'⟩ := exists_between (lt_min ht1 ht2)
  let η := β - (dm ((I ⊕ L) ⊕ M) + τ)
  have hη : 0 < η := sub_pos.mpr hβ
  have hu := exponent b C θ' s R Cσ hb hC hCσ h0 hk hs ω hbox hgr σ
    hσ1 hσR hσs hZ β (lt_min_iff.mp hβ').1 (lt_min_iff.mp hβ').2
  have hl := ae_sections_of_bind ω σ (cube_lower R η hη (ω.bind σ) hνR)
  filter_upwards [hu, hl] with A hA hA'
  filter_upwards [hA, hA'] with x hx hx'
  filter_upwards [hx, hx'] with N hN hN'
  let q := (2 : ℝ) ^ (-((dm ((I ⊕ L) ⊕ M) + η) * N))
  let t := (2 : ℝ) ^ (-(τ * N))
  have hq : 0 < q := by unfold q; positivity
  have he : (2 : ℝ) ^ (-(β * N)) = q * t := by
    unfold q t
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    unfold η
    ring
  rw [he] at hN
  have hh : ENNReal.ofReal q * (σ A).map (PA A) (cube N (PA A x)) ≤
      ENNReal.ofReal (q * t) := by
    refine le_trans ?_ hN
    exact mul_le_mul' hN' le_rfl
  have hh' := remove_factor hq hh
  rw [inv_mul_cancel_left₀ hq.ne'] at hh'
  exact hh'

private lemma dyadic_scale (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ N : ℕ, (2 : ℝ) ^ N * r ≤ 1 ∧ 1 < (2 : ℝ) ^ (N + 1) * r := by
  have h : ∃ n : ℕ, 1 < (2 : ℝ) ^ n * r := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / r) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, (div_lt_iff₀ hr).mp hn⟩
  have hne : Nat.find h ≠ 0 := by
    intro he
    have hh := Nat.find_spec h
    rw [he, pow_zero, one_mul] at hh
    exact (not_lt_of_ge hr1) hh
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hne
  refine ⟨N, le_of_not_gt (Nat.find_min h (by omega)), ?_⟩
  have hh := Nat.find_spec h
  rw [hN] at hh
  exact hh

private lemma gaussian_ball :
    ∃ B : ℝ, 0 < B ∧ ∀ (ν : Measure (ι → ℝ)) (N : ℕ) (P : ℝ),
      (∀ y, ν (cube N y) ≤ ENNReal.ofReal P) →
      ∀ (x : ι → ℝ) (r : ℝ), 0 < r → (2 : ℝ) ^ N * r ≤ 1 →
        ν (closedBall x r) ≤ ENNReal.ofReal (B * P) := by
  obtain ⟨C, hC, hgauss⟩ := cube_gauss (ι := ι)
  let a := Real.exp (-Real.pi * dm ι)
  have ha : 0 < a := Real.exp_pos _
  refine ⟨a⁻¹ * C, by positivity, ?_⟩
  intro ν N P hp x r hr hscale
  have hl : ENNReal.ofReal a * ν (closedBall x r) ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (-Real.pi *
        ((4 : ℝ) ^ N * nsq (x - y)))) ∂ν := by
    calc
      _ = ∫⁻ y, (closedBall x r).indicator (fun _ ↦ ENNReal.ofReal a) y ∂ν := by
        rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
      _ ≤ _ := by
        apply lintegral_mono
        intro y
        by_cases hy : y ∈ closedBall x r
        · rw [Set.indicator_of_mem hy]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr Real.pi_pos.le)
          have hxy : ‖x - y‖ ≤ r := by
            rw [← dist_eq_norm, dist_comm]
            exact mem_closedBall.mp hy
          have h4 : (4 : ℝ) ^ N = ((2 : ℝ) ^ N) ^ 2 := by
            rw [← pow_mul, mul_comm N, pow_mul]
            norm_num
          calc
            _ ≤ (4 : ℝ) ^ N * (dm ι * r ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              refine (nsq_le (x - y)).trans ?_
              gcongr
            _ = dm ι * ((2 : ℝ) ^ N * r) ^ 2 := by rw [h4]; ring
            _ ≤ dm ι * 1 ^ 2 := by gcongr
            _ = dm ι := by ring
        · rw [Set.indicator_of_notMem hy]
          exact bot_le
  have hu := hl.trans (hgauss ν N (ENNReal.ofReal P) hp x)
  rw [← ENNReal.ofReal_mul hC.le] at hu
  rw [mul_assoc]
  exact remove_factor ha hu

private lemma ball_of_cubes (τ : ℝ) (hτ : 0 < τ) (i : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ν : Measure (ι → ℝ), ν univ ≤ 1 →
      (∀ N : ℕ, i ≤ N → ∀ y,
        ν (cube N y) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(τ * N)))) →
      ∀ x r, 0 < r → ν (closedBall x r) ≤ ENNReal.ofReal (B * r ^ τ) := by
  obtain ⟨C, hC, hball⟩ := gaussian_ball (ι := ι)
  let D := (2 : ℝ) ^ i + 2
  have hD : 0 < D := by unfold D; positivity
  have hD2 : 2 ≤ D := by unfold D; linarith [show 0 < (2 : ℝ) ^ i by positivity]
  refine ⟨(C + 1) * D ^ τ, by positivity, ?_⟩
  intro ν hν hc x r hr
  rw [mul_assoc, ← Real.mul_rpow hD.le hr.le]
  by_cases hlarge : 1 ≤ D * r
  · refine (measure_mono (subset_univ _)).trans (hν.trans ?_)
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact one_le_mul_of_one_le_of_one_le (by linarith)
      (Real.one_le_rpow hlarge hτ.le)
  · have hsmall : D * r < 1 := lt_of_not_ge hlarge
    have hr1 : r ≤ 1 := by nlinarith
    obtain ⟨N, hN, hN'⟩ := dyadic_scale r hr hr1
    have hi : i ≤ N := by
      by_contra! h
      have hp : (2 : ℝ) ^ (N + 1) ≤ (2 : ℝ) ^ i :=
        pow_le_pow_right₀ (by norm_num) h
      have hp' : (2 : ℝ) ^ i ≤ D := by unfold D; linarith
      exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right (hp.trans hp') hr.le).trans
        hsmall.le)) hN'
    refine (hball ν N _ (hc N hi) x r hr hN).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hpow : (2 : ℝ) ^ (-(τ * N)) = (((2 : ℝ) ^ N)⁻¹) ^ τ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm τ]
    rw [hpow]
    have hbase : ((2 : ℝ) ^ N)⁻¹ ≤ D * r := by
      rw [inv_le_iff_one_le_mul₀ (by positivity : 0 < (2 : ℝ) ^ N)]
      rw [pow_succ] at hN'
      calc
        1 ≤ (2 : ℝ) ^ N * 2 * r := hN'.le
        _ ≤ (2 : ℝ) ^ N * D * r := by gcongr
        _ = _ := by ring
    exact mul_le_mul (by linarith) (Real.rpow_le_rpow (by positivity) hbase hτ.le)
      (by positivity) (by positivity)

private lemma measurable_cell (N : ℕ) :
    Measurable (cell N : (ι → ℝ) → ι → ℤ) := by
  unfold cell
  fun_prop

private lemma measurable_cube (N : ℕ) (x : ι → ℝ) : MeasurableSet (cube N x) := by
  exact measurableSet_eq_fun (measurable_cell N) measurable_const

private lemma measurable_section_mass {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (σ : Kernel X Y) (hσ1 : ∀ a, σ a univ ≤ 1)
    {S : Set (X × Y)} (hS : MeasurableSet S) :
    Measurable fun a ↦ σ a {y | (a, y) ∈ S} := by
  letI : IsFiniteKernel σ := ⟨⟨1, by simp, hσ1⟩⟩
  have hf : Measurable (S.indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
    measurable_const.indicator hS
  have h : Measurable (fun a ↦ ∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, y) ∂σ a) := by
    first
    | exact hf.lintegral_kernel_prod_right'
    | exact hf.lintegral_kernel_prod_right' σ
  convert h using 1
  funext a
  have hs : MeasurableSet {y | (a, y) ∈ S} :=
    hS.preimage (measurable_const.prodMk measurable_id)
  change σ a {y | (a, y) ∈ S} =
    ∫⁻ y, {y | (a, y) ∈ S}.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂σ a
  rw [lintegral_indicator hs, setLIntegral_const, one_mul]

private lemma section_kernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (σ : Kernel X Y) (hσ1 : ∀ a, σ a univ ≤ 1)
    {S : Set (X × Y)} (hS : MeasurableSet S) :
    ∃ σ' : Kernel X Y, ∀ a, σ' a = (σ a).restrict {y | (a, y) ∈ S} := by
  refine ⟨⟨fun a ↦ (σ a).restrict {y | (a, y) ∈ S}, ?_⟩, fun _ ↦ rfl⟩
  apply Measure.measurable_of_measurable_coe
  intro U hU
  simp only [Measure.restrict_apply hU]
  exact measurable_section_mass σ hσ1 ((hU.preimage measurable_snd).inter hS)

private def goodSet (σ : Kernel (M → κ → ℝ) (κ ⊕ M → ℝ)) (τ : ℝ) (i : ℕ) :
    Set ((M → κ → ℝ) × (κ ⊕ M → ℝ)) :=
  {p | ∀ N : ℕ, i ≤ N →
    (σ p.1).map (PA p.1) (cube N (PA p.1 p.2)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(τ * N)))}

private lemma measurable_projected_cube (σ : Kernel (M → κ → ℝ) (κ ⊕ M → ℝ))
    (hσ1 : ∀ A, σ A univ ≤ 1) (N : ℕ) :
    Measurable fun p : (M → κ → ℝ) × (κ ⊕ M → ℝ) ↦
      (σ p.1).map (PA p.1) (cube N (PA p.1 p.2)) := by
  let σ₀ : Kernel ((M → κ → ℝ) × (κ ⊕ M → ℝ)) (κ ⊕ M → ℝ) :=
    ⟨fun p ↦ σ p.1, σ.measurable.comp measurable_fst⟩
  let S : Set (((M → κ → ℝ) × (κ ⊕ M → ℝ)) × (κ ⊕ M → ℝ)) :=
    {p | cell N (PA p.1.1 p.2) = cell N (PA p.1.1 p.1.2)}
  have hS : MeasurableSet S := by
    apply measurableSet_eq_fun
    · exact (measurable_cell N).comp (continuous_PA₂.measurable.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    · exact (measurable_cell N).comp (continuous_PA₂.measurable.comp measurable_fst)
  have h := measurable_section_mass σ₀ (fun p ↦ hσ1 p.1) hS
  convert h using 1
  funext p
  rw [Measure.map_apply (continuous_PA p.1).measurable (measurable_cube N _)]
  rfl

private lemma measurable_goodSet (σ : Kernel (M → κ → ℝ) (κ ⊕ M → ℝ))
    (hσ1 : ∀ A, σ A univ ≤ 1) (τ : ℝ) (i : ℕ) :
    MeasurableSet (goodSet σ τ i) := by
  unfold goodSet
  simp only [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro N
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_le (measurable_projected_cube σ hσ1 N) measurable_const

private lemma restricted_cube (σ : Kernel (M → κ → ℝ) (κ ⊕ M → ℝ))
    (τ : ℝ) (i : ℕ) (A : M → κ → ℝ) (N : ℕ) (hi : i ≤ N) (y : M → ℝ) :
    ((σ A).restrict {x | (A, x) ∈ goodSet σ τ i}).map (PA A) (cube N y) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(τ * N))) := by
  let U := PA A ⁻¹' cube N y
  let V := {x | (A, x) ∈ goodSet σ τ i}
  have hm := (continuous_PA A).measurable
  have hU : MeasurableSet U := (measurable_cube N y).preimage hm
  rw [Measure.map_apply hm (measurable_cube N y), Measure.restrict_apply hU]
  change σ A (U ∩ V) ≤ _
  by_cases h : (U ∩ V).Nonempty
  · obtain ⟨x, hx, hx'⟩ := h
    have he : cell N (PA A x) = cell N y := hx
    have he' : cube N (PA A x) = cube N y := by
      unfold cube
      rw [he]
    have hp : (σ A).map (PA A) (cube N (PA A x)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(τ * N))) := hx' N hi
    rw [he', Measure.map_apply hm (measurable_cube N y)] at hp
    exact (measure_mono inter_subset_left).trans hp
  · rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty]
    exact bot_le

private def rect (A : M → κ → ℝ) (x : κ ⊕ M → ℝ) (r R : ℝ) :
    Set (κ ⊕ M → ℝ) :=
  {z | ‖PA A (z - x)‖ ≤ r ∧ ∀ i, |z (Sum.inl i) - x (Sum.inl i)| ≤ R}

private lemma rect_subset_ball (b : ℝ) (hb : 0 < b) {A : M → κ → ℝ}
    (hA : A ∈ closedBall 0 b) (x : κ ⊕ M → ℝ) (r R : ℝ)
    (hr : 0 < r) (hrR : r ≤ R) :
    rect A x r R ⊆ closedBall x ((1 + dm κ * b) * R) := by
  have hR := hr.trans_le hrR
  have hAn : ‖A‖ ≤ b := by simpa [mem_closedBall] using hA
  have hcoord : ∀ a i, |A a i| ≤ b := by
    intro a i
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (A a) i).trans ((norm_le_pi_norm A a).trans hAn)
  rintro z ⟨hz, hz'⟩
  rw [mem_closedBall, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (1 + dm κ * b) * R)).mpr
  rintro (i | a)
  · change ‖z (Sum.inl i) - x (Sum.inl i)‖ ≤ _
    rw [Real.norm_eq_abs]
    refine (hz' i).trans ?_
    nlinarith [show 0 ≤ dm κ * b * R by positivity]
  · have hsum : |∑ i, A a i * (z - x) (Sum.inl i)| ≤ dm κ * (b * R) := by
      calc
        _ ≤ ∑ i, |A a i * (z - x) (Sum.inl i)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : κ, b * R := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul]
          exact mul_le_mul (hcoord a i) (hz' i) (abs_nonneg _) hb.le
        _ = _ := by simp [dm]
    have hp : |PA A (z - x) a| ≤ r := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (PA A (z - x)) a).trans hz
    rw [Real.norm_eq_abs]
    calc
      _ = |PA A (z - x) a + ∑ i, A a i * (z - x) (Sum.inl i)| := by
        simp only [PA, sub_add_cancel]
      _ ≤ |PA A (z - x) a| + |∑ i, A a i * (z - x) (Sum.inl i)| :=
        abs_add_le _ _
      _ ≤ r + dm κ * (b * R) := add_le_add hp hsum
      _ ≤ _ := by linarith

private lemma growth_all {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (s C : ℝ) (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hμ : μ univ ≤ 1) (hg : Growth μ s C) (x : X) (u : ℝ) (hu : 0 < u) :
    μ (closedBall x u) ≤ ENNReal.ofReal ((C + 1) * u ^ s) := by
  by_cases h : u ≤ 1
  · refine (hg x u hu h).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine (measure_mono (subset_univ _)).trans (hμ.trans ?_)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (one_le_mul_of_one_le_of_one_le (by linarith)
        (Real.one_le_rpow (le_of_not_ge h) hs))

private lemma interpolate_mass (B D s τ t r R : ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hr : 0 < r) (hR : 0 < R) {q : ℝ≥0∞}
    (hq : q ≤ ENNReal.ofReal (B * R ^ s))
    (hq' : q ≤ ENNReal.ofReal (D * r ^ τ)) :
    q ≤ ENNReal.ofReal (B ^ t * D ^ (1 - t) * r ^ (τ * (1 - t)) * R ^ (s * t)) := by
  have hfin : q ≠ ∞ := (hq.trans_lt ENNReal.ofReal_lt_top).ne
  have h₁ : q.toReal ≤ B * R ^ s := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hq
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have h₂ : q.toReal ≤ D * r ^ τ := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hq'
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  rcases eq_or_lt_of_le ENNReal.toReal_nonneg (a := (0 : ℝ)) (b := q.toReal) with hz | hz
  · rw [← hz]
    positivity
  · calc
      _ = q.toReal ^ t * q.toReal ^ (1 - t) := by
        rw [← Real.rpow_add hz, show t + (1 - t) = 1 by ring, Real.rpow_one]
      _ ≤ (B * R ^ s) ^ t * (D * r ^ τ) ^ (1 - t) := by
        exact mul_le_mul (Real.rpow_le_rpow hz.le h₁ ht)
          (Real.rpow_le_rpow hz.le h₂ (sub_nonneg.mpr ht1))
          (by positivity) (by positivity)
      _ = _ := by
        rw [Real.mul_rpow hB (by positivity), Real.mul_rpow hD (by positivity),
          ← Real.rpow_mul hR.le, ← Real.rpow_mul hr.le]
        ring

private lemma rectangle_estimate (b Cσ s τ t : ℝ)
    (hb : 0 < b) (hCσ : 0 ≤ Cσ) (hs : 0 ≤ s) (hτ : 0 < τ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (σ : Kernel (M → κ → ℝ) (κ ⊕ M → ℝ))
    (hσ1 : ∀ A, σ A univ ≤ 1) (hσs : ∀ A, Growth (σ A) s Cσ)
    (i : ℕ) (σ' : Kernel (M → κ → ℝ) (κ ⊕ M → ℝ))
    (hσ' : ∀ A, σ' A = (σ A).restrict {x | (A, x) ∈ goodSet σ τ i}) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ A ∈ closedBall (0 : M → κ → ℝ) b,
      ∀ x r R, 0 < r → r ≤ R →
        σ' A (rect A x r R) ≤ ENNReal.ofReal
          (B * r ^ (τ * (1 - t)) * R ^ (s * t)) := by
  obtain ⟨D, hD, hp⟩ := ball_of_cubes (ι := M) τ hτ i
  let H := 1 + dm κ * b
  let E := (Cσ + 1) * H ^ s
  have hH : 0 < H := by unfold H; positivity
  have hE : 0 < E := by unfold E; positivity
  refine ⟨E ^ t * D ^ (1 - t), by positivity, ?_⟩
  intro A hA x r R hr hrR
  have hR := hr.trans_le hrR
  have hle : σ' A ≤ σ A := by
    rw [hσ']
    exact Measure.restrict_le_self
  have hm := (continuous_PA A).measurable
  have hp1 : (σ' A).map (PA A) univ ≤ 1 := by
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]
    exact (hle _).trans (hσ1 A)
  have hp2 : ∀ N : ℕ, i ≤ N → ∀ y,
      (σ' A).map (PA A) (cube N y) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(τ * N))) := by
    intro N hi y
    rw [hσ']
    exact restricted_cube σ τ i A N hi y
  apply interpolate_mass E D s τ t r R hE.le hD.le ht ht1 hr hR
  · refine (hle _).trans ((measure_mono (rect_subset_ball b hb hA x r R hr hrR)).trans ?_)
    have h := growth_all (σ A) s Cσ hs hCσ (hσ1 A) (hσs A) x (H * R) (by positivity)
    rw [Real.mul_rpow hH.le hR.le, ← mul_assoc] at h
    exact h
  · have h := hp _ hp1 hp2 (PA A x) r hr
    rw [Measure.map_apply hm measurableSet_closedBall] at h
    refine (measure_mono ?_).trans h
    intro z hz
    change PA A z ∈ closedBall (PA A x) r
    rw [mem_closedBall, dist_eq_norm, ← PA_sub]
    exact hz.1

private lemma PA_scale (A : M → κ → ℝ) (c : ℝ) (x : κ ⊕ M → ℝ) :
    PA A (c • x) = c • PA A x := by
  funext a
  simp only [PA, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private noncomputable def shrink (D : ℝ) (hD : 0 < D) :
    (ι → ℝ) ≃ᵐ (ι → ℝ) where
  toFun x := D⁻¹ • x
  invFun x := D • x
  left_inv x := by
    change D • (D⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hD.ne', one_smul]
  right_inv x := by
    change D⁻¹ • (D • x) = x
    rw [smul_smul, inv_mul_cancel₀ hD.ne', one_smul]
  measurable_toFun := by
    change Measurable (fun x : ι → ℝ ↦ D⁻¹ • x)
    fun_prop
  measurable_invFun := by
    change Measurable (fun x : ι → ℝ ↦ D • x)
    fun_prop

private lemma shrink_null (D d : ℝ) (hD : 0 < D) (hd : 0 ≤ d)
    {K : Set (κ ⊕ M → ℝ)} {A : M → κ → ℝ} {x : κ ⊕ M → ℝ}
    (hx : x ∈ nullPts d K A) :
    shrink D hD x ∈ nullPts d (shrink D hD '' K) A := by
  let e := shrink (ι := κ ⊕ M) D hD
  let S := {z | z ∈ K ∧ PA A z = PA A x}
  have hz : μH[d] S = 0 := hx.2
  have hc : 0 < D⁻¹ := inv_pos.mpr hD
  let c : ℝ≥0 := ⟨D⁻¹, hc.le⟩
  have he : LipschitzWith c e := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (D⁻¹ • x) (D⁻¹ • y) ≤ D⁻¹ * dist x y
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc, dist_eq_norm]
  refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
  have hsub : {z | z ∈ e '' K ∧ PA A z = PA A (e x)} ⊆ e '' S := by
    rintro _ ⟨⟨z, hzK, rfl⟩, heq⟩
    refine ⟨z, ⟨hzK, ?_⟩, rfl⟩
    change PA A (D⁻¹ • z) = PA A (D⁻¹ • x) at heq
    rw [PA_scale, PA_scale] at heq
    funext a
    exact mul_left_cancel₀ hc.ne' (congrFun heq a)
  apply measure_mono_null hsub
  apply bot_unique
  first
  | exact (he.hausdorffMeasure_image_le hd S).trans (by simp [hz])
  | exact (he.hausdorffMeasure_image_le S hd).trans (by simp [hz])
  | exact (he.hausdorffMeasure_image_le hd (s := S)).trans (by simp [hz])

private lemma shrink_rect (D : ℝ) (hD : 0 < D) (A : M → κ → ℝ)
    (x : κ ⊕ M → ℝ) (r R : ℝ) :
    shrink D hD ⁻¹' rect A (shrink D hD x) r R ⊆ rect A x (D * r) (D * R) := by
  intro z hz
  obtain ⟨hz₁, hz₂⟩ := hz
  have hc : 0 < D⁻¹ := inv_pos.mpr hD
  constructor
  · change ‖PA A (D⁻¹ • z - D⁻¹ • x)‖ ≤ r at hz₁
    rw [← smul_sub, PA_scale, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
      ← div_eq_inv_mul, div_le_iff₀ hD, mul_comm r] at hz₁
    exact hz₁
  · intro i
    have h := hz₂ i
    change |D⁻¹ * z (Sum.inl i) - D⁻¹ * x (Sum.inl i)| ≤ R at h
    rw [← mul_sub, abs_mul, abs_of_pos hc, ← div_eq_inv_mul,
      div_le_iff₀ hD, mul_comm R] at h
    exact h

private lemma ae_equiv_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ : Measure X) {p : Y → Prop}
    (h : ∀ᵐ x ∂μ, p (e x)) : ∀ᵐ y ∂μ.map e, p y := by
  rw [ae_iff, e.measurableEmbedding.map_apply]
  exact ae_iff.mp h

private lemma zero_of_univ {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (h : μ univ = 0) : μ = 0 := by
  apply Measure.ext
  intro U _
  simpa using measure_mono_null (subset_univ U) h

private lemma no_null_unbounded (b C θ' θ ε CF : ℝ)
    (hb : 0 < b) (hC : 0 ≤ C) (h0 : 0 ≤ θ') (h1 : θ' < θ)
    (h2 : θ < dm I) (hε : 0 < ε) (hCF : 0 ≤ CF)
    {K : Set ((I ⊕ L) ⊕ M → ℝ)} (hK : IsCompact K)
    (ω : Measure (M → I ⊕ L → ℝ)) [IsFiniteMeasure ω]
    (hbox : ω (closedBall 0 b)ᶜ = 0)
    (hgr : Growth ω (dm M * dm (I ⊕ L) - θ') C)
    (σ : Kernel (M → I ⊕ L → ℝ) ((I ⊕ L) ⊕ M → ℝ))
    (hσ1 : ∀ A, σ A univ ≤ 1) (hσK : ∀ A, σ A Kᶜ = 0)
    (hnull : ∀ᵐ A ∂ω, ∀ᵐ x ∂σ A, x ∈ nullPts (dm I) K A)
    (hrect : ∀ᵐ A ∂ω, ∀ᵐ x ∂σ A, ∀ r R : ℝ, 0 < r → r ≤ R →
      σ A (rect A x r R) ≤ ENNReal.ofReal
        (CF * r ^ (dm M - dm I + θ + ε) * R ^ (2 * dm I - θ))) :
    ∀ᵐ A ∂ω, σ A = 0 := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  let D := 2 * (max R₀ 1)
  have hD : 0 < D := by unfold D; positivity
  have hRD : R₀ ≤ D / 2 := by
    unfold D
    linarith [le_max_left R₀ (1 : ℝ)]
  let e := shrink (ι := (I ⊕ L) ⊕ M) D hD
  have he : Continuous e := by
    change Continuous (fun x : (I ⊕ L) ⊕ M → ℝ ↦ D⁻¹ • x)
    fun_prop
  have hK' : IsCompact (e '' K) := hK.image he
  have hK2 : e '' K ⊆ closedBall 0 (1 / 2) := by
    rintro _ ⟨x, hx, rfl⟩
    have hn : ‖x‖ ≤ R₀ := by simpa [mem_closedBall] using hR₀ hx
    rw [mem_closedBall, dist_zero_right]
    change ‖D⁻¹ • x‖ ≤ 1 / 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD),
      ← div_eq_inv_mul, div_le_iff₀ hD]
    linarith
  let σ' : Kernel (M → I ⊕ L → ℝ) ((I ⊕ L) ⊕ M → ℝ) :=
    ⟨fun A ↦ (σ A).map e, by
      apply Measure.measurable_of_measurable_coe
      intro U hU
      simp only [Measure.map_apply e.measurable hU]
      exact σ.measurable_coe (hU.preimage e.measurable)⟩
  have hmass : ∀ A, σ' A univ = σ A univ := by
    intro A
    change (σ A).map e univ = _
    rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ]
  have hσ'1 : ∀ A, σ' A univ ≤ 1 := fun A ↦ (hmass A).le.trans (hσ1 A)
  have hσ'K : ∀ A, σ' A (e '' K)ᶜ = 0 := by
    intro A
    change (σ A).map e (e '' K)ᶜ = 0
    rw [e.measurableEmbedding.map_apply]
    apply measure_mono_null _ (hσK A)
    intro x hx hxK
    exact hx ⟨x, hxK, rfl⟩
  have hnull' : ∀ᵐ A ∂ω, ∀ᵐ x ∂σ' A, x ∈ nullPts (dm I) (e '' K) A := by
    filter_upwards [hnull] with A hA
    apply ae_equiv_map e (σ A)
    filter_upwards [hA] with x hx
    exact shrink_null D (dm I) hD (by positivity) hx
  let u := dm M - dm I + θ + ε
  let v := 2 * dm I - θ
  let B := CF * D ^ u * D ^ v
  have hB : 0 ≤ B := by unfold B; positivity
  have hrect' : ∀ᵐ A ∂ω, ∀ᵐ x ∂σ' A, ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ 1 →
      σ' A (rect A x r R) ≤ ENNReal.ofReal (B * r ^ u * R ^ v) := by
    filter_upwards [hrect] with A hA
    apply ae_equiv_map e (σ A)
    filter_upwards [hA] with x hx
    intro r R hr hrR _
    change (σ A).map e (rect A (e x) r R) ≤ _
    rw [e.measurableEmbedding.map_apply]
    refine (measure_mono (shrink_rect D hD A x r R)).trans ?_
    refine (hx (D * r) (D * R) (by positivity)
      (mul_le_mul_of_nonneg_left hrR hD.le)).trans ?_
    have hR := hr.trans_le hrR
    change ENNReal.ofReal (CF * (D * r) ^ u * (D * R) ^ v) ≤ _
    rw [Real.mul_rpow hD.le hr.le, Real.mul_rpow hD.le hR.le]
    unfold B
    apply le_of_eq
    congr 1
    ring
  have hz := no_null_of_rect b C θ' θ ε B hb hC h0 h1 h2 hε hB hK' hK2
    ω hbox hgr σ' hσ'1 hσ'K hnull' hrect'
  filter_upwards [hz] with A hA
  apply zero_of_univ
  rw [← hmass A, hA]
  <;> simp

private lemma good_restriction_zero (b C Cσ s θ' θ τ t ε : ℝ)
    (hb : 0 < b) (hC : 0 ≤ C) (hCσ : 0 ≤ Cσ)
    (h0 : 0 ≤ θ') (h1 : θ' < θ) (h2 : θ < dm I)
    (hs : 0 ≤ s) (hτ : 0 < τ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hε : 0 < ε)
    (he₁ : τ * (1 - t) = dm M - dm I + θ + ε)
    (he₂ : s * t = 2 * dm I - θ)
    {K : Set ((I ⊕ L) ⊕ M → ℝ)} (hK : IsCompact K)
    (ω : Measure (M → I ⊕ L → ℝ)) [IsFiniteMeasure ω]
    (hbox : ω (closedBall 0 b)ᶜ = 0)
    (hgr : Growth ω (dm M * dm (I ⊕ L) - θ') C)
    (σ : Kernel (M → I ⊕ L → ℝ) ((I ⊕ L) ⊕ M → ℝ))
    (hσ1 : ∀ A, σ A univ ≤ 1) (hσK : ∀ A, σ A Kᶜ = 0)
    (hσs : ∀ A, Growth (σ A) s Cσ)
    (hnull : ∀ᵐ A ∂ω, ∀ᵐ x ∂σ A, x ∈ nullPts (dm I) K A)
    (i : ℕ) :
    ∀ᵐ A ∂ω, σ A {x | (A, x) ∈ goodSet σ τ i} = 0 := by
  obtain ⟨σ', hσ'⟩ := section_kernel σ hσ1 (measurable_goodSet σ hσ1 τ i)
  have hle : ∀ A, σ' A ≤ σ A := by
    intro A
    rw [hσ']
    exact Measure.restrict_le_self
  have hσ'1 : ∀ A, σ' A univ ≤ 1 := fun A ↦ (hle A _).trans (hσ1 A)
  have hσ'K : ∀ A, σ' A Kᶜ = 0 := fun A ↦ bot_unique ((hle A _).trans (hσK A).le)
  have hnull' : ∀ᵐ A ∂ω, ∀ᵐ x ∂σ' A, x ∈ nullPts (dm I) K A := by
    filter_upwards [hnull] with A hA
    exact (ae_mono (hle A)) hA
  obtain ⟨B, hB, hrect⟩ := rectangle_estimate b Cσ s τ t hb hCσ hs hτ ht ht1
    σ hσ1 hσs i σ' hσ'
  have hbox' : ∀ᵐ A ∂ω, A ∈ closedBall 0 b := ae_iff.mpr hbox
  have hrect' : ∀ᵐ A ∂ω, ∀ᵐ x ∂σ' A, ∀ r R : ℝ, 0 < r → r ≤ R →
      σ' A (rect A x r R) ≤ ENNReal.ofReal
        (B * r ^ (dm M - dm I + θ + ε) * R ^ (2 * dm I - θ)) := by
    filter_upwards [hbox'] with A hA
    apply Eventually.of_forall
    intro x r R hr hrR
    rw [← he₁, ← he₂]
    exact hrect A hA x r R hr hrR
  have hz := no_null_unbounded b C θ' θ ε B hb hC h0 h1 h2 hε hB hK ω
    hbox hgr σ' hσ'1 hσ'K hnull' hrect'
  filter_upwards [hz] with A hA
  have h : σ' A univ = 0 := by simp [hA]
  rw [hσ' A, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h
  exact h

private lemma zero_of_good_sets (ω : Measure (M → κ → ℝ))
    (σ : Kernel (M → κ → ℝ) (κ ⊕ M → ℝ)) (τ : ℝ)
    (hgood : ∀ᵐ A ∂ω, ∀ᵐ x ∂σ A, ∀ᶠ N : ℕ in atTop,
      (σ A).map (PA A) (cube N (PA A x)) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(τ * N))))
    (hz : ∀ i : ℕ, ∀ᵐ A ∂ω, σ A {x | (A, x) ∈ goodSet σ τ i} = 0) :
    ∀ᵐ A ∂ω, σ A = 0 := by
  filter_upwards [hgood, ae_all_iff.mpr hz] with A hA hA'
  have hbad : ∀ᵐ x ∂σ A, ∀ i : ℕ, (A, x) ∉ goodSet σ τ i := by
    apply ae_all_iff.mpr
    intro i
    rw [ae_iff]
    simpa only [not_not] using hA' i
  have hf : ∀ᵐ _x ∂σ A, False := by
    filter_upwards [hA, hbad] with x hx hx'
    obtain ⟨i, hi⟩ := eventually_atTop.1 hx
    exact hx' i hi
  apply zero_of_univ
  simpa [ae_iff] using hf

theorem except_core (b C Cσ δ α θ' : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (hCσ : 0 ≤ Cσ)
    (hM : 1 ≤ Fintype.card M) (hMI : Fintype.card M ≤ Fintype.card I)
    (hL : Fintype.card L ≤ Fintype.card M + 1) (hδ : 0 < δ) (hδ1 : δ < 1) (hα : 0 < α)
    (hαγ : α < if Fintype.card M = 1 then δ ^ 2 / (dm M + dm I) else δ / (dm M + dm I))
    (h0 : 0 ≤ θ') (hθ : θ' < dm I - dm M + α)
    {K : Set ((I ⊕ L) ⊕ M → ℝ)} (hK : IsCompact K) (ω : Measure (M → I ⊕ L → ℝ))
    [IsFiniteMeasure ω] (hbox : ω (closedBall 0 b)ᶜ = 0)
    (hgr : Growth ω (dm M * dm (I ⊕ L) - θ') C)
    (σ : Kernel (M → I ⊕ L → ℝ) ((I ⊕ L) ⊕ M → ℝ)) (hσ1 : ∀ A, σ A univ ≤ 1)
    (hσK : ∀ A, σ A Kᶜ = 0) (hσs : ∀ A, Growth (σ A) (dm M + dm I + δ) Cσ)
    (hnull : ∀ᵐ A ∂ω, ∀ᵐ x ∂σ A, x ∈ nullPts (dm I) K A) : ∀ᵐ A ∂ω, σ A = 0 := by
  obtain ⟨had, τ, hτ, htau, ht1, ht2⟩ :=
    choose_exponents δ α θ' hM hMI hL hδ hδ1 hα hαγ hθ
  let s := dm M + dm I + δ
  let θ := dm I - dm M + α
  let t := (dm M + dm I - α) / s
  let ε := τ * (1 - t) - α
  have hm : 1 ≤ dm M := by exact_mod_cast hM
  have hj : dm M ≤ dm I := by exact_mod_cast hMI
  have hs : 0 < s := by unfold s; linarith
  have hθ2 : θ < dm I := by unfold θ; linarith
  have hθ' : θ' < dm I := hθ.trans hθ2
  have hs' : 2 * dm M + θ' < s := by unfold s; linarith
  have hsp : dm I + dm M < s := by unfold s; linarith
  have ha : dm M + θ' < dm I + 1 := by linarith
  have ht : 0 ≤ t := div_nonneg (by linarith) hs.le
  have ht' : t ≤ 1 := by
    unfold t
    rw [div_le_iff₀ hs]
    unfold s
    linarith
  have hε : 0 < ε := sub_pos.mpr htau
  have he₁ : τ * (1 - t) = dm M - dm I + θ + ε := by
    unfold θ ε
    ring
  have he₂ : s * t = 2 * dm I - θ := by
    unfold t θ
    rw [mul_div_cancel₀ _ hs.ne']
    ring
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
  have hp := projected_exponent b C Cσ s θ' τ R hb hC hCσ h0 hθ' hs' hsp ha
    ht1 ht2 hK hKR ω hbox hgr σ hσ1 hσK hσs hnull
  apply zero_of_good_sets ω σ τ hp
  intro i
  exact good_restriction_zero b C Cσ s θ' θ τ t ε hb hC hCσ h0 hθ hθ2
    hs.le hτ ht ht' hε he₁ he₂ hK ω hbox hgr σ hσ1 hσK hσs hnull i

end NullSec
