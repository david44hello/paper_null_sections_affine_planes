-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Core

/-!
# Elementary tools

Gaussian sums over dyadic shells, affine changes of variables, and integrals over sum types.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

/-- The weights of the dyadic shells. -/
noncomputable def shw (i : ℕ) : ℝ := Real.exp Real.pi * Real.exp (-Real.pi * (4 : ℝ) ^ i / 4)

theorem shw_pos (i : ℕ) : 0 < shw i := by unfold shw; positivity

/-- A Gaussian integral is bounded by the masses of the dyadic sublevel sets. -/
theorem lintegral_exp_shell {X : Type*} [MeasurableSpace X] (σ : Measure X) (ρ : X → ℝ)
    (hρ : Measurable ρ) (h0 : ∀ z, 0 ≤ ρ z) (B : ℕ → ℝ≥0∞)
    (hB : ∀ i : ℕ, σ {z | ρ z ≤ 2 ^ i} ≤ B i) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (-Real.pi * ρ z ^ 2)) ∂σ ≤
      ∑' i : ℕ, ENNReal.ofReal (shw i) * B i := by
  have hm : ∀ i : ℕ, MeasurableSet {z | ρ z ≤ 2 ^ i} := fun i ↦
    measurableSet_le hρ measurable_const
  have hpt : ∀ z, ENNReal.ofReal (Real.exp (-Real.pi * ρ z ^ 2)) ≤
      ∑' i : ℕ, ({z | ρ z ≤ 2 ^ i}).indicator (fun _ ↦ ENNReal.ofReal (shw i)) z := by
    intro z
    have hex : ∃ i : ℕ, ρ z ≤ 2 ^ i := by
      obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (ρ z) (one_lt_two : (1 : ℝ) < 2)
      exact ⟨i, hi.le⟩
    classical
    set i := Nat.find hex with hi
    have h1 : ρ z ≤ 2 ^ i := Nat.find_spec hex
    refine le_trans ?_ (ENNReal.le_tsum i)
    rw [indicator_of_mem (show z ∈ {z | ρ z ≤ 2 ^ i} from h1)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [shw, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h]
      nlinarith [Real.pi_pos, sq_nonneg (ρ z)]
    · have h2 : ¬ ρ z ≤ 2 ^ (i - 1) := Nat.find_min hex (by omega)
      have h3 : (4 : ℝ) ^ i / 4 ≤ ρ z ^ 2 := by
        have h4 : (4 : ℝ) ^ i / 4 = ((2 : ℝ) ^ (i - 1)) ^ 2 := by
          obtain ⟨l, hl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
          rw [hl, Nat.add_sub_cancel, ← pow_mul, mul_comm, pow_mul, pow_succ]
          norm_num
        rw [h4]
        exact pow_le_pow_left₀ (by positivity) (not_le.1 h2).le 2
      nlinarith [Real.pi_pos]
  calc ∫⁻ z, ENNReal.ofReal (Real.exp (-Real.pi * ρ z ^ 2)) ∂σ
      ≤ ∫⁻ z, ∑' i : ℕ, ({z | ρ z ≤ 2 ^ i}).indicator (fun _ ↦ ENNReal.ofReal (shw i)) z ∂σ :=
        lintegral_mono hpt
    _ = ∑' i : ℕ, ∫⁻ z, ({z | ρ z ≤ 2 ^ i}).indicator (fun _ ↦ ENNReal.ofReal (shw i)) z ∂σ :=
        lintegral_tsum fun i ↦ (measurable_const.indicator (hm i)).aemeasurable
    _ ≤ ∑' i : ℕ, ENNReal.ofReal (shw i) * B i := by
        refine ENNReal.tsum_le_tsum fun i ↦ ?_
        rw [lintegral_indicator (hm i), setLIntegral_const]
        gcongr
        exact hB i

/-- The shell weights beat every power. -/
theorem shw_sum (e : ℝ) : ∃ S : ℝ, 0 < S ∧
    ∑' i : ℕ, ENNReal.ofReal (shw i * (2 : ℝ) ^ (i * e)) ≤ ENNReal.ofReal S := by
  obtain ⟨n, hn⟩ := exists_nat_ge (e + 1)
  have hbd : ∀ i : ℕ, shw i * (2 : ℝ) ^ (i * e) ≤
      (Real.exp Real.pi * Real.exp 1 * n.factorial) * (1 / 2 : ℝ) ^ i := by
    intro i
    set x : ℝ := 2 ^ i with hx
    have hx1 : 1 ≤ x := one_le_pow₀ one_le_two
    have hx0 : 0 < x := by linarith
    have h4 : (4 : ℝ) ^ i = x ^ 2 := by
      rw [hx, ← pow_mul, mul_comm, pow_mul]; norm_num
    have h1 : Real.exp (-Real.pi * (4 : ℝ) ^ i / 4) ≤ Real.exp 1 * Real.exp (-x) := by
      rw [← Real.exp_add, h4]
      refine Real.exp_le_exp.2 ?_
      nlinarith [Real.pi_gt_three, sq_nonneg (x - 2)]
    have h2 : x ^ n ≤ n.factorial * Real.exp x := by
      have := Real.pow_div_factorial_le_exp x hx0.le n
      rwa [div_le_iff₀' (by positivity)] at this
    have h3 : (2 : ℝ) ^ (i * e) * x ≤ x ^ n := by
      have h5 : (2 : ℝ) ^ (i * e) = x ^ e := by
        rw [hx, ← Real.rpow_natCast 2 i, ← Real.rpow_mul two_pos.le]
      rw [h5, ← Real.rpow_natCast x n]
      calc x ^ e * x = x ^ (e + 1) := by rw [Real.rpow_add_one hx0.ne']
        _ ≤ x ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hn
    have h6 : (1 / 2 : ℝ) ^ i = x⁻¹ := by rw [hx, one_div, inv_pow]
    have h7 : Real.exp (-x) * (2 : ℝ) ^ (i * e) ≤ n.factorial * x⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hx0, mul_assoc]
      calc Real.exp (-x) * ((2 : ℝ) ^ (i * e) * x) ≤ Real.exp (-x) * (n.factorial * Real.exp x) := by
            exact mul_le_mul_of_nonneg_left (h3.trans h2) (Real.exp_pos _).le
        _ = n.factorial := by
            rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    calc shw i * (2 : ℝ) ^ (i * e)
        ≤ Real.exp Real.pi * (Real.exp 1 * Real.exp (-x)) * (2 : ℝ) ^ (i * e) := by
          unfold shw; gcongr
      _ = Real.exp Real.pi * Real.exp 1 * (Real.exp (-x) * (2 : ℝ) ^ (i * e)) := by ring
      _ ≤ Real.exp Real.pi * Real.exp 1 * (n.factorial * x⁻¹) := by gcongr
      _ = _ := by rw [h6]; ring
  refine ⟨(Real.exp Real.pi * Real.exp 1 * n.factorial) * 2, by positivity, ?_⟩
  have hs : Summable fun i : ℕ ↦ (Real.exp Real.pi * Real.exp 1 * n.factorial) * (1 / 2 : ℝ) ^ i :=
    summable_geometric_two.mul_left _
  calc ∑' i : ℕ, ENNReal.ofReal (shw i * (2 : ℝ) ^ (i * e))
      ≤ ∑' i : ℕ, ENNReal.ofReal
          ((Real.exp Real.pi * Real.exp 1 * n.factorial) * (1 / 2 : ℝ) ^ i) :=
        ENNReal.tsum_le_tsum fun i ↦ ENNReal.ofReal_le_ofReal (hbd i)
    _ = ENNReal.ofReal (∑' i : ℕ,
          (Real.exp Real.pi * Real.exp 1 * n.factorial) * (1 / 2 : ℝ) ^ i) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity) hs).symm
    _ = _ := by rw [tsum_mul_left, tsum_geometric_two]

/-- An affine change of variables. -/
theorem lintegral_affine (c : ι → ℝ) {s : ℝ} (hs : 0 < s) (F : (ι → ℝ) → ℝ≥0∞) :
    ∫⁻ x, F (c + s • x) = ENNReal.ofReal ((s ^ Fintype.card ι)⁻¹) * ∫⁻ x, F x := by
  have h1 : ∫⁻ x, F (c + s • x) = ∫⁻ x, F (s • x) := by
    have h := lintegral_add_left_eq_self (μ := (volume : Measure (ι → ℝ)))
      (fun x ↦ F (s • x)) (s⁻¹ • c)
    rw [← h]
    refine lintegral_congr fun x ↦ ?_
    rw [smul_add, smul_inv_smul₀ hs.ne']
  rw [h1]
  have h2 := Measure.map_addHaar_smul (volume : Measure (ι → ℝ)) hs.ne'
  have h3 : ∫⁻ x, F (s • x) = ∫⁻ x, F x ∂((volume : Measure (ι → ℝ)).map (s • ·)) :=
    ((Homeomorph.smulOfNeZero s hs.ne').toMeasurableEquiv.measurableEmbedding.lintegral_map F).symm
  rw [h3, h2, lintegral_smul_measure, Module.finrank_fintype_fun_eq_card,
    abs_of_pos (by positivity), smul_eq_mul]

theorem lintegral_sumType (F : (ι ⊕ κ → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F z = ∫⁻ a : ι → ℝ, ∫⁻ b : κ → ℝ, F (Sum.elim a b) := by
  have h := (volume_measurePreserving_sumPiEquivProdPi_symm fun _ : ι ⊕ κ ↦ ℝ).lintegral_comp hF
  rw [← h, Measure.volume_eq_prod, lintegral_prod
    (fun a ↦ F ((MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ κ ↦ ℝ).symm a))
    (hF.comp (MeasurableEquiv.measurable _)).aemeasurable]
  exact lintegral_congr fun a ↦ lintegral_congr fun b ↦ congrArg F (by funext i; cases i <;> rfl)

/-- A measure on a compact set with a ball bound has bounded mass. -/
theorem mass_le_compact {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {K : Set X}
    (hK : IsCompact K) (e C : ℝ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ ω : Measure X, ω Kᶜ = 0 → Growth ω e C → ω univ ≤ ENNReal.ofReal C₁ := by
  obtain ⟨t, -, hfin, hcov⟩ := hK.finite_cover_balls (e := 1) one_pos
  refine ⟨hfin.toFinset.card * |C| + 1, by positivity, fun ω hω hg ↦ ?_⟩
  have h1 : ω K ≤ ∑ x ∈ hfin.toFinset, ω (closedBall x 1) := by
    refine (measure_mono (hcov.trans ?_)).trans (measure_biUnion_finset_le _ _)
    intro z hz
    simp only [mem_iUnion] at hz ⊢
    obtain ⟨x, hx, hzx⟩ := hz
    exact ⟨x, hfin.mem_toFinset.2 hx, ball_subset_closedBall hzx⟩
  have h2 : ∑ x ∈ hfin.toFinset, ω (closedBall x 1) ≤
      ENNReal.ofReal (hfin.toFinset.card * |C|) := by
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal |C|) fun x _ ↦ ?_).trans ?_
    · refine (hg x 1 one_pos le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.one_rpow, mul_one]; exact le_abs_self C
    · rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  calc ω univ ≤ ω K + ω Kᶜ := by
        rw [← union_compl_self K]; exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (hfin.toFinset.card * |C| + 1) := by
        rw [hω, add_zero]
        exact (h1.trans h2).trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- The volume of a ball of matrices. -/
theorem volume_closedBall_mat (X : M → κ → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    volume (closedBall X u) = ENNReal.ofReal ((2 * u) ^ (Fintype.card M * Fintype.card κ)) := by
  rw [volume_pi_closedBall X hu]
  simp only [Real.volume_pi_closedBall _ hu]
  rw [Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (by positivity), ← pow_mul,
    mul_comm (Fintype.card κ)]

/-- The Cauchy-Schwarz inequality for nonnegative functions. -/
theorem cs_lintegral {X : Type*} [MeasurableSpace X] (μ : Measure X) {f g : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤ (∫⁻ x, f x ^ 2 ∂μ) * ∫⁻ x, g x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h
  calc (∫⁻ x, f x * g x ∂μ) ^ 2 ≤
        ((∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

/-- The order of three integrals is reversed. -/
theorem lintegral_swap3 {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) (τ : Measure Z) [SFinite μ] [SFinite ν] [SFinite τ]
    (F : X → Y → Z → ℝ≥0∞) (hF : Measurable fun p : X × Y × Z ↦ F p.1 p.2.1 p.2.2) :
    ∫⁻ x, ∫⁻ y, ∫⁻ z, F x y z ∂τ ∂ν ∂μ = ∫⁻ z, ∫⁻ y, ∫⁻ x, F x y z ∂μ ∂ν ∂τ := by
  have h1 : ∀ x, ∫⁻ y, ∫⁻ z, F x y z ∂τ ∂ν = ∫⁻ z, ∫⁻ y, F x y z ∂ν ∂τ := fun x ↦
    lintegral_lintegral_swap (f := fun y z ↦ F x y z) (hF.comp measurable_prodMk_left).aemeasurable
  have h2 : ∀ z, ∫⁻ x, ∫⁻ y, F x y z ∂ν ∂μ = ∫⁻ y, ∫⁻ x, F x y z ∂μ ∂ν := fun z ↦
    lintegral_lintegral_swap (f := fun x y ↦ F x y z) (hF.comp (by fun_prop :
      Measurable fun p : X × Y ↦ (p.1, p.2, z))).aemeasurable
  have h3 : Measurable fun q : X × Z ↦ ∫⁻ y, F q.1 y q.2 ∂ν :=
    Measurable.lintegral_prod_right' (f := fun q : (X × Z) × Y ↦ F q.1.1 q.2 q.1.2)
      (hF.comp (by fun_prop : Measurable fun q : (X × Z) × Y ↦ (q.1.1, q.2, q.1.2)))
  simp only [h1]
  rw [lintegral_lintegral_swap (f := fun x z ↦ ∫⁻ y, F x y z ∂ν) h3.aemeasurable]
  simp only [h2]

/-- A power weight is bounded by a sum of Gaussians. -/
theorem weight_le_gauss (e : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (u : ℝ) (ξ : ι → ℝ), 0 < u →
    ENNReal.ofReal ((1 + u * ‖ξ‖) ^ e) ≤ ∑' i : ℕ, ENNReal.ofReal (C * ((2 : ℝ) ^ e) ^ i) *
      ENNReal.ofReal (Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ i * u * ξ j) ^ 2)) := by
  refine ⟨2 ^ |e| * Real.exp (Real.pi * (4 * dm ι)), by positivity, fun u ξ hu ↦ ?_⟩
  have hy : 0 ≤ u * ‖ξ‖ := by positivity
  obtain ⟨i, h1, h2⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ 1 + u * ‖ξ‖ by linarith) one_lt_two
  refine le_trans ?_ (ENNReal.le_tsum i)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (1 + u * ‖ξ‖) ^ e ≤ 2 ^ |e| * ((2 : ℝ) ^ e) ^ i := by
    rw [Real.rpow_pow_comm two_pos.le]
    rcases le_total 0 e with he | he
    · rw [abs_of_nonneg he, ← Real.mul_rpow two_pos.le (by positivity), ← pow_succ']
      exact Real.rpow_le_rpow (by positivity) h2.le he
    · calc (1 + u * ‖ξ‖) ^ e ≤ ((2 : ℝ) ^ i) ^ e :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h1 he
        _ ≤ _ := le_mul_of_one_le_left (by positivity)
            (Real.one_le_rpow one_le_two (abs_nonneg e))
  have h4 : ∑ j, ((2 : ℝ)⁻¹ ^ i * u * ξ j) ^ 2 ≤ 4 * dm ι := by
    have h5 : ∀ j ∈ Finset.univ, ((2 : ℝ)⁻¹ ^ i * u * ξ j) ^ 2 ≤ 4 := fun j _ ↦ by
      have h6 : |(2 : ℝ)⁻¹ ^ i * u * ξ j| ≤ 2 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ)⁻¹ ^ i * u), mul_assoc]
        calc (2 : ℝ)⁻¹ ^ i * (u * |ξ j|) ≤ (2 : ℝ)⁻¹ ^ i * 2 ^ (i + 1) := by
              gcongr
              have : u * |ξ j| ≤ u * ‖ξ‖ := by gcongr; exact norm_le_pi_norm ξ j
              linarith
          _ = 2 := by rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
      calc _ = |(2 : ℝ)⁻¹ ^ i * u * ξ j| ^ 2 := (sq_abs _).symm
        _ ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h6 2
        _ = 4 := by norm_num
    simpa [dm, mul_comm] using Finset.sum_le_card_nsmul Finset.univ _ _ h5
  have h7 : 1 ≤ Real.exp (Real.pi * (4 * dm ι)) *
      Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ i * u * ξ j) ^ 2) := by
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    nlinarith [Real.pi_pos]
  calc (1 + u * ‖ξ‖) ^ e ≤ 2 ^ |e| * ((2 : ℝ) ^ e) ^ i * 1 := by rw [mul_one]; exact h3
    _ ≤ 2 ^ |e| * ((2 : ℝ) ^ e) ^ i * (Real.exp (Real.pi * (4 * dm ι)) *
        Real.exp (-Real.pi * ∑ j, ((2 : ℝ)⁻¹ ^ i * u * ξ j) ^ 2)) := by gcongr
    _ = _ := by ring

/-- The mass of a set is an average of the masses of its parts in small balls. -/
theorem ball_average (ω : Measure (M → κ → ℝ)) [SFinite ω] {S : Set (M → κ → ℝ)}
    (hS : MeasurableSet S) {u : ℝ} (hu : 0 ≤ u) :
    ENNReal.ofReal ((2 * u) ^ (Fintype.card M * Fintype.card κ)) * ω S =
      ∫⁻ X', ω (S ∩ closedBall X' u) := by
  let T : Set ((M → κ → ℝ) × (M → κ → ℝ)) := {p | p.2 ∈ S ∧ dist p.2 p.1 ≤ u}
  have hT : MeasurableSet T := (measurable_snd hS).inter
    (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const)
  have h1 : ∀ X', ω (S ∩ closedBall X' u) = ∫⁻ X, T.indicator (fun _ ↦ 1) (X', X) ∂ω := by
    intro X'
    have h2 : MeasurableSet (S ∩ closedBall X' u) := hS.inter measurableSet_closedBall
    rw [← lintegral_indicator_one h2]
    rfl
  have h3 : ∀ X, ∫⁻ X', T.indicator (fun _ ↦ (1 : ℝ≥0∞)) (X', X) =
      S.indicator (fun _ ↦ ENNReal.ofReal ((2 * u) ^ (Fintype.card M * Fintype.card κ))) X := by
    intro X
    by_cases hX : X ∈ S
    · rw [indicator_of_mem hX, ← volume_closedBall_mat X hu,
        ← lintegral_indicator_one measurableSet_closedBall]
      refine lintegral_congr fun X' ↦ ?_
      by_cases h4 : dist X X' ≤ u
      · rw [indicator_of_mem (show (X', X) ∈ T from ⟨hX, h4⟩),
          indicator_of_mem (show X' ∈ closedBall X u from by rwa [mem_closedBall, dist_comm])]
        rfl
      · rw [indicator_of_notMem (show (X', X) ∉ T from fun h ↦ h4 h.2),
          indicator_of_notMem (show X' ∉ closedBall X u from by rwa [mem_closedBall, dist_comm])]
    · rw [indicator_of_notMem hX, ← lintegral_zero (μ := (volume : Measure (M → κ → ℝ)))]
      exact lintegral_congr fun X' ↦ indicator_of_notMem (show (X', X) ∉ T from fun h ↦ hX h.1) _
  simp only [h1]
  rw [lintegral_lintegral_swap (f := fun X' X ↦ T.indicator (fun _ ↦ (1 : ℝ≥0∞)) (X', X))
    (measurable_const.indicator hT).aemeasurable]
  simp only [h3]
  rw [lintegral_indicator_const hS]

end NullSec
