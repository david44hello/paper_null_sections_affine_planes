-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Translate

/-!
# Almost every matrix, small codimension of the flag

The ball bound suffices when `k ≤ 2j`.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

private theorem matrix_growth (b : ℝ) :
    Growth (volume.restrict (closedBall (0 : M → κ → ℝ) b))
      (dm M * dm κ - 0) ((2 : ℝ) ^ (Fintype.card κ * Fintype.card M)) := by
  classical
  intro X u hu _
  have hsub : closedBall X u ⊆
      Set.pi univ (fun a ↦ Set.pi univ (fun i ↦ Icc (X a i - u) (X a i + u))) := by
    intro Y hY a _ i _
    rw [mem_closedBall, dist_eq_norm] at hY
    have hai := (norm_le_pi_norm ((Y - X) a) i).trans
      ((norm_le_pi_norm (Y - X) a).trans hY)
    rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, abs_le] at hai
    exact ⟨by linarith [hai.1], by linarith [hai.2]⟩
  have hlen (a : M) (i : κ) : X a i + u - (X a i - u) = 2 * u := by ring
  have hd : dm M * dm κ - 0 = ((Fintype.card κ * Fintype.card M : ℕ) : ℝ) := by
    simp [dm, mul_comm]
  rw [Measure.restrict_apply measurableSet_closedBall]
  refine (measure_mono (inter_subset_left.trans hsub)).trans ?_
  simp only [volume_pi_pi, Real.volume_Icc, hlen, Finset.prod_const, Finset.card_univ]
  rw [hd, Real.rpow_natCast, ← mul_pow, ENNReal.ofReal_pow (by positivity), pow_mul]

private theorem global_ball {s C : ℝ} (hs : 0 ≤ s) (ρ : Measure (ι → ℝ))
    (h1 : ρ univ ≤ 1) (hg : Growth ρ s C) (x : ι → ℝ) (u : ℝ) (hu : 0 < u) :
    ρ (closedBall x u) ≤ ENNReal.ofReal (max C 1 * u ^ s) := by
  by_cases hu1 : u ≤ 1
  · refine (hg x u hu hu1).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · refine (measure_mono (subset_univ _)).trans (h1.trans ?_)
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact one_le_mul_of_one_le_of_one_le (le_max_right _ _)
      (Real.one_le_rpow (le_of_not_ge hu1) hs)

private theorem scale_compact {K : Set (ι → ℝ)} (hK : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ (fun x : ι → ℝ ↦ c • x) '' K ⊆ closedBall 0 (1 / 2) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ι → ℝ)
  let B := max 1 R
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨(2 * B)⁻¹, by positivity, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxB : ‖x‖ ≤ B := by
    have hxR := hR hx
    rw [mem_closedBall, dist_zero_right] at hxR
    exact hxR.trans (le_max_right _ _)
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (show 0 < (2 * B)⁻¹ by positivity)]
  calc
    (2 * B)⁻¹ * ‖x‖ ≤ (2 * B)⁻¹ * B :=
      mul_le_mul_of_nonneg_left hxB (by positivity)
    _ = 1 / 2 := by field_simp

private theorem scale_embedding {c : ℝ} (hc : 0 < c) :
    MeasurableEmbedding (fun x : ι → ℝ ↦ c • x) := by
  let f : (ι → ℝ) → (ι → ℝ) := fun x ↦ c • x
  let g : (ι → ℝ) → (ι → ℝ) := fun x ↦ c⁻¹ • x
  have hf : Measurable f := by
    dsimp only [f]
    fun_prop
  have hg : Measurable g := by
    dsimp only [g]
    fun_prop
  have hgf : Function.LeftInverse g f := by
    intro x
    simp [g, f, smul_smul, hc.ne']
  have hfg : Function.LeftInverse f g := by
    intro x
    simp [g, f, smul_smul, hc.ne']
  change MeasurableEmbedding f
  refine ⟨hgf.injective, hf, ?_⟩
  intro S hS
  have he : f '' S = g ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change g (f x) ∈ S
      rwa [hgf x]
    · intro hy
      exact ⟨g y, hy, hfg y⟩
  rw [he]
  exact hg hS

private theorem scale_ball {c s C : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    (ρ : Measure (ι → ℝ)) (h1 : ρ univ ≤ 1) (hg : Growth ρ s C)
    (x : ι → ℝ) (u : ℝ) (hu : 0 < u) :
    ρ.map (fun z ↦ c • z) (closedBall x u) ≤
      ENNReal.ofReal ((max C 1 * (c⁻¹) ^ s) * u ^ s) := by
  have he : MeasurableEmbedding (fun z : ι → ℝ ↦ c • z) :=
    scale_embedding hc
  have hsub : (fun z : ι → ℝ ↦ c • z) ⁻¹' closedBall x u ⊆
      closedBall (c⁻¹ • x) (c⁻¹ * u) := by
    intro z hz
    change c • z ∈ closedBall x u at hz
    rw [mem_closedBall] at hz ⊢
    calc
      dist z (c⁻¹ • x) = dist (c⁻¹ • (c • z)) (c⁻¹ • x) := by
        rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      _ = c⁻¹ * dist (c • z) x := by
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hc), dist_eq_norm]
      _ ≤ c⁻¹ * u := mul_le_mul_of_nonneg_left hz (by positivity)
  rw [he.map_apply]
  refine (measure_mono hsub).trans ?_
  calc
    ρ (closedBall (c⁻¹ • x) (c⁻¹ * u)) ≤
        ENNReal.ofReal (max C 1 * (c⁻¹ * u) ^ s) :=
      global_ball hs ρ h1 hg _ _ (by positivity)
    _ = ENNReal.ofReal ((max C 1 * (c⁻¹) ^ s) * u ^ s) := by
      rw [Real.mul_rpow (inv_pos.mpr hc).le hu.le, mul_assoc]

private theorem PA_scale (A : M → κ → ℝ) (c : ℝ) (z : κ ⊕ M → ℝ) :
    PA A (c • z) = c • PA A z := by
  funext a
  simp only [PA, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem scale_hausdorff_null {c d : ℝ} (hd : 0 < d)
    (S : Set (ι → ℝ)) (hS : μH[d] S = 0) :
    μH[d] ((fun z : ι → ℝ ↦ c • z) '' S) = 0 := by
  have hLip : LipschitzWith ‖c‖₊ (fun z : ι → ℝ ↦ c • z) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp [dist_eq_norm, ← smul_sub, norm_smul]
  refine le_antisymm ?_ bot_le
  apply le_trans
  · apply hLip.hausdorffMeasure_image_le <;> first | exact hd.le | exact hd
  · simp [hS]

private theorem scale_nullPts {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    {K : Set (κ ⊕ M → ℝ)} {A : M → κ → ℝ} {x : κ ⊕ M → ℝ}
    (hx : x ∈ nullPts d K A) :
    c • x ∈ nullPts d ((fun z : κ ⊕ M → ℝ ↦ c • z) '' K) A := by
  rcases hx with ⟨hxK, hzero⟩
  let S := {z | z ∈ K ∧ PA A z = PA A x}
  have hS : μH[d] S = 0 := hzero
  refine ⟨⟨x, hxK, rfl⟩, measure_mono_null ?_
    (scale_hausdorff_null (c := c) hd S hS)⟩
  rintro z ⟨⟨y, hy, rfl⟩, he⟩
  rw [PA_scale, PA_scale] at he
  have hy' : PA A y = PA A x := by
    simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using
      congrArg (fun w : M → ℝ ↦ c⁻¹ • w) he
  exact ⟨y, ⟨hy, hy'⟩, rfl⟩

private theorem grid_point {r R w : ℝ} (hr : 0 < r) (hw : |w| ≤ R) :
    ∃ j : Fin (⌊2 * R / r⌋₊ + 1), |w - ((j.val : ℝ) * r - R)| ≤ r := by
  rw [abs_le] at hw
  have hw0 : 0 ≤ (w + R) / r := div_nonneg (by linarith [hw.1]) hr.le
  have hm : ⌊(w + R) / r⌋₊ ≤ ⌊2 * R / r⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [hw.2]) hr.le)
  refine ⟨⟨⌊(w + R) / r⌋₊, Nat.lt_succ_of_le hm⟩, ?_⟩
  have hl := (le_div_iff₀ hr).mp (Nat.floor_le hw0)
  have hu := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one ((w + R) / r))
  change |w - ((⌊(w + R) / r⌋₊ : ℝ) * r - R)| ≤ r
  rw [abs_le]
  constructor <;> linarith

private theorem grid_size {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ((⌊2 * R / r⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * R / r := by
  have hR := hr.trans_le hrR
  have hf := Nat.floor_le (show 0 ≤ 2 * R / r by positivity)
  rw [Nat.cast_add, Nat.cast_one]
  calc
    (⌊2 * R / r⌋₊ : ℝ) + 1 ≤ 2 * R / r + 1 := by linarith
    _ = (2 * R + r) / r := by rw [add_div, div_self hr.ne']
    _ ≤ 3 * R / r := div_le_div_of_nonneg_right (by linarith) hr.le

private theorem graph_distance {b r : ℝ} (hr : 0 < r)
    {A : M → κ → ℝ} (hA : A ∈ closedBall 0 b)
    (y : κ ⊕ M → ℝ) (v : κ → ℝ)
    (hy : ‖PA A y‖ ≤ r) (hv : ∀ i, |y (Sum.inl i) - v i| ≤ r) :
    ‖y - up A v‖ ≤ (1 + dm κ * b) * r := by
  have hnA : ‖A‖ ≤ b := by
    simpa only [mem_closedBall, dist_zero_right] using hA
  have hb : 0 ≤ b := (norm_nonneg _).trans hnA
  have hd : 0 ≤ dm κ * b := mul_nonneg (Nat.cast_nonneg _) hb
  have hD : 0 ≤ (1 + dm κ * b) * r :=
    mul_nonneg (add_nonneg zero_le_one hd) hr.le
  refine (pi_norm_le_iff_of_nonneg hD).2 ?_
  rintro (i | a)
  · change ‖y (Sum.inl i) - v i‖ ≤ _
    rw [Real.norm_eq_abs]
    exact (hv i).trans (by nlinarith [mul_nonneg hd hr.le])
  · have hp : |PA A y a| ≤ r := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (PA A y) a).trans hy
    have ha (i : κ) : |A a i| ≤ b := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (A a) i).trans ((norm_le_pi_norm A a).trans hnA)
    have he : y (Sum.inr a) - up A v (Sum.inr a) =
        PA A y a + ∑ i, A a i * (y (Sum.inl i) - v i) := by
      simp only [PA, up, Sum.elim_inr, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [Pi.sub_apply, Real.norm_eq_abs, he]
    calc
      |PA A y a + ∑ i, A a i * (y (Sum.inl i) - v i)| ≤
          |PA A y a| + |∑ i, A a i * (y (Sum.inl i) - v i)| :=
        abs_add_le _ _
      _ ≤ r + ∑ i, |A a i * (y (Sum.inl i) - v i)| :=
        add_le_add hp (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ r + ∑ _i : κ, b * r := by
        refine add_le_add le_rfl (Finset.sum_le_sum ?_)
        intro i _
        rw [abs_mul]
        exact mul_le_mul (ha i) (hv i) (abs_nonneg _) hb
      _ = (1 + dm κ * b) * r := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        unfold dm
        ring

private theorem grid_cover {b r R : ℝ} (hr : 0 < r)
    {A : M → κ → ℝ} (hA : A ∈ closedBall 0 b) (x : κ ⊕ M → ℝ) :
    {z | ‖PA A (z - x)‖ ≤ r ∧ ∀ i, |z (Sum.inl i) - x (Sum.inl i)| ≤ R} ⊆
      ⋃ j : κ → Fin (⌊2 * R / r⌋₊ + 1),
        closedBall (x + up A (fun i ↦ ((j i).val : ℝ) * r - R))
          ((1 + dm κ * b) * r) := by
  classical
  rintro z ⟨hz, hz'⟩
  have hg := fun i ↦ grid_point hr (hz' i)
  choose j hj using hg
  refine mem_iUnion.mpr ⟨j, ?_⟩
  let v : κ → ℝ := fun i ↦ ((j i).val : ℝ) * r - R
  change z ∈ closedBall (x + up A v) ((1 + dm κ * b) * r)
  rw [mem_closedBall, dist_eq_norm,
    show z - (x + up A v) = (z - x) - up A v by abel]
  exact graph_distance hr hA (z - x) v hz hj

private theorem rect_mass {b C s : ℝ} (hb : 0 < b) (hC : 0 ≤ C)
    (ρ : Measure (κ ⊕ M → ℝ))
    (hg : ∀ x u, 0 < u → ρ (closedBall x u) ≤ ENNReal.ofReal (C * u ^ s))
    {A : M → κ → ℝ} (hA : A ∈ closedBall 0 b) (x : κ ⊕ M → ℝ)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ρ {z | ‖PA A (z - x)‖ ≤ r ∧ ∀ i, |z (Sum.inl i) - x (Sum.inl i)| ≤ R} ≤
      ENNReal.ofReal ((3 * R / r) ^ dm κ *
        (C * ((1 + dm κ * b) * r) ^ s)) := by
  classical
  let n := ⌊2 * R / r⌋₊ + 1
  let D := 1 + dm κ * b
  have hD : 0 < D := by
    dsimp only [D, dm]
    positivity
  let B (j : κ → Fin n) :=
    closedBall (x + up A (fun i ↦ ((j i).val : ℝ) * r - R)) (D * r)
  have hB (j : κ → Fin n) : ρ (B j) ≤ ENNReal.ofReal (C * (D * r) ^ s) :=
    hg _ _ (mul_pos hD hr)
  have hn : (n : ℝ) ≤ 3 * R / r := grid_size hr hrR
  calc
    ρ {z | ‖PA A (z - x)‖ ≤ r ∧ ∀ i, |z (Sum.inl i) - x (Sum.inl i)| ≤ R} ≤
        ρ (⋃ j : κ → Fin n, B j) :=
      measure_mono (grid_cover hr hA x)
    _ ≤ ∑' j : κ → Fin n, ρ (B j) := by
      apply measure_iUnion_le
    _ ≤ ∑ _j : κ → Fin n, ENNReal.ofReal (C * (D * r) ^ s) := by
      rw [tsum_fintype]
      exact Finset.sum_le_sum fun j _ ↦ hB j
    _ = ENNReal.ofReal ((n : ℝ) ^ Fintype.card κ * (C * (D * r) ^ s)) := by
      rw [ENNReal.ofReal_mul (show 0 ≤ (n : ℝ) ^ Fintype.card κ by positivity),
        ENNReal.ofReal_pow (show 0 ≤ (n : ℝ) by positivity)]
      simp [nsmul_eq_mul, Fintype.card_fun]
    _ ≤ ENNReal.ofReal ((3 * R / r) ^ dm κ * (C * (D * r) ^ s)) := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [dm, Real.rpow_natCast]
      exact pow_le_pow_left₀ (Nat.cast_nonneg n) hn _

private theorem rect_powers {m j k s t C D r R : ℝ}
    (hk : k ≤ 2 * j) (ht : 0 ≤ t) (hs : m + j + t + t ≤ s)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : 0 < r) (hrR : r ≤ R) (hR1 : R ≤ 1) :
    (3 * R / r) ^ k * (C * (D * r) ^ s) ≤
      ((3 : ℝ) ^ (2 * j) * (C * D ^ s)) *
        r ^ (m - j + t + t) * R ^ (2 * j - t) := by
  have hR : 0 < R := hr.trans_le hrR
  have hq : 1 ≤ 3 * R / r := by
    rw [le_div_iff₀ hr]
    linarith
  have hr' : r ^ (s - 2 * j) ≤ r ^ (m - j + t + t) :=
    Real.rpow_le_rpow_of_exponent_ge hr (hrR.trans hR1) (by linarith)
  have hR' : R ^ (2 * j) ≤ R ^ (2 * j - t) :=
    Real.rpow_le_rpow_of_exponent_ge hR hR1 (by linarith)
  calc
    (3 * R / r) ^ k * (C * (D * r) ^ s) ≤
        (3 * R / r) ^ (2 * j) * (C * (D * r) ^ s) :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hq hk) (by positivity)
    _ = ((3 : ℝ) ^ (2 * j) * (C * D ^ s)) * r ^ (s - 2 * j) * R ^ (2 * j) := by
      rw [Real.div_rpow (by positivity) hr.le,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hR.le,
        Real.mul_rpow hD hr.le, Real.rpow_sub hr]
      ring
    _ ≤ _ := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hr' (by positivity))
        hR' (by positivity) (by positivity)

private theorem small_normalized (b s C : ℝ) (hb : 0 < b) (hC : 0 ≤ C)
    (hI : 1 ≤ Fintype.card I) (hL : Fintype.card L ≤ Fintype.card I)
    (hs : dm M + dm I < s)
    {K : Set ((I ⊕ L) ⊕ M → ℝ)} (hK : IsCompact K) (hK2 : K ⊆ closedBall 0 (1 / 2))
    (σ : Kernel (M → I ⊕ L → ℝ) ((I ⊕ L) ⊕ M → ℝ))
    (hσ1 : ∀ A, σ A univ ≤ 1) (hσK : ∀ A, σ A Kᶜ = 0)
    (hg : ∀ A x u, 0 < u → σ A (closedBall x u) ≤ ENNReal.ofReal (C * u ^ s))
    (hnull : ∀ᵐ A ∂(volume.restrict (closedBall 0 b)), ∀ᵐ x ∂σ A, x ∈ nullPts (dm I) K A) :
    ∀ᵐ A ∂(volume.restrict (closedBall 0 b)), σ A = 0 := by
  let ω : Measure (M → I ⊕ L → ℝ) := volume.restrict (closedBall 0 b)
  haveI : IsFiniteMeasure ω := by
    constructor
    dsimp only [ω]
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (isCompact_closedBall _ _).measure_lt_top
  have hbox : ω (closedBall 0 b)ᶜ = 0 := by
    dsimp only [ω]
    rw [Measure.restrict_apply measurableSet_closedBall.compl]
    simp
  have hmem : ∀ᵐ A ∂ω, A ∈ closedBall 0 b := ae_iff.mpr hbox
  have hj : 1 ≤ dm I := by
    unfold dm
    exact_mod_cast hI
  have hl : dm L ≤ dm I := by
    unfold dm
    exact_mod_cast hL
  have hk : dm (I ⊕ L) ≤ 2 * dm I := by
    simp only [dm, Fintype.card_sum, Nat.cast_add]
    unfold dm at hl
    linarith
  let t := min ((s - dm M - dm I) / 4) (1 / 2 : ℝ)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have ht1 : t ≤ 1 / 2 := min_le_right _ _
  have ht2 : t ≤ (s - dm M - dm I) / 4 := min_le_left _ _
  have htj : t < dm I := by linarith
  have hst : dm M + dm I + t + t ≤ s := by linarith
  let D := 1 + dm (I ⊕ L) * b
  have hD : 0 < D := by
    dsimp only [D, dm]
    positivity
  let CF := (3 : ℝ) ^ (2 * dm I) * (C * D ^ s)
  have hCF : 0 ≤ CF := by
    dsimp only [CF]
    positivity
  let Cv := (2 : ℝ) ^ (Fintype.card (I ⊕ L) * Fintype.card M)
  have hCv : 0 ≤ Cv := by
    dsimp only [Cv]
    positivity
  have hgr : Growth ω (dm M * dm (I ⊕ L) - 0) Cv :=
    matrix_growth b
  refine no_null_of_rect (I := I) (L := L) (M := M)
    b Cv 0 t t CF hb hCv le_rfl ht htj ht hCF hK hK2
    ω hbox hgr σ hσ1 hσK hnull ?_
  filter_upwards [hmem] with A hA
  refine Filter.Eventually.of_forall ?_
  intro x r R hr hrR hR
  refine (rect_mass hb hC (σ A) (hg A) hA x hr hrR).trans
    (ENNReal.ofReal_le_ofReal ?_)
  exact rect_powers hk ht.le hst hC hD.le hr hrR hR

theorem small_core (b s Cσ : ℝ) (hb : 0 < b) (hCσ : 0 ≤ Cσ) (hI : 1 ≤ Fintype.card I)
    (hL : Fintype.card L ≤ Fintype.card I) (hs : dm M + dm I < s)
    {K : Set ((I ⊕ L) ⊕ M → ℝ)} (hK : IsCompact K)
    (σ : Kernel (M → I ⊕ L → ℝ) ((I ⊕ L) ⊕ M → ℝ)) (hσ1 : ∀ A, σ A univ ≤ 1)
    (hσK : ∀ A, σ A Kᶜ = 0) (hσs : ∀ A, Growth (σ A) s Cσ)
    (hnull : ∀ᵐ A ∂(volume.restrict (closedBall 0 b)), ∀ᵐ x ∂σ A, x ∈ nullPts (dm I) K A) :
    ∀ᵐ A ∂(volume.restrict (closedBall 0 b)), σ A = 0 := by
  have hj : 1 ≤ dm I := by
    unfold dm
    exact_mod_cast hI
  have hm : 0 ≤ dm M := Nat.cast_nonneg _
  have hs0 : 0 ≤ s := by linarith
  have hj0 : 0 < dm I := by linarith
  obtain ⟨c, hc, hsmall⟩ := scale_compact hK
  let f : ((I ⊕ L) ⊕ M → ℝ) → ((I ⊕ L) ⊕ M → ℝ) := fun x ↦ c • x
  have hf : Continuous f := by
    dsimp only [f]
    fun_prop
  have he : MeasurableEmbedding f := scale_embedding hc
  have hK' : IsCompact (f '' K) := hK.image hf
  have hK2 : f '' K ⊆ closedBall 0 (1 / 2) := hsmall
  let τ := σ.map f
  have hτ (A : M → I ⊕ L → ℝ) : τ A = (σ A).map f := by
    dsimp only [τ]
    apply Kernel.map_apply
    exact he.measurable
  have hmass (A : M → I ⊕ L → ℝ) : τ A univ = σ A univ := by
    rw [hτ, he.map_apply, preimage_univ]
  have hτ1 : ∀ A, τ A univ ≤ 1 := by
    intro A
    rw [hmass]
    exact hσ1 A
  have hτK : ∀ A, τ A (f '' K)ᶜ = 0 := by
    intro A
    rw [hτ, he.map_apply]
    refine measure_mono_null ?_ (hσK A)
    intro x hx
    exact fun hxK ↦ hx ⟨x, hxK, rfl⟩
  let C' := max Cσ 1 * (c⁻¹) ^ s
  have hC' : 0 ≤ C' := by
    dsimp only [C']
    exact mul_nonneg (hCσ.trans (le_max_left _ _)) (by positivity)
  have hg : ∀ A x u, 0 < u → τ A (closedBall x u) ≤ ENNReal.ofReal (C' * u ^ s) := by
    intro A x u hu
    rw [hτ]
    exact scale_ball hc hs0 (σ A) (hσ1 A) (hσs A) x u hu
  have hn : ∀ᵐ A ∂(volume.restrict (closedBall 0 b)),
      ∀ᵐ x ∂τ A, x ∈ nullPts (dm I) (f '' K) A := by
    filter_upwards [hnull] with A hA
    rw [hτ, ae_iff, he.map_apply]
    refine measure_mono_null ?_ (ae_iff.mp hA)
    intro x hx
    exact fun hx' ↦ hx (scale_nullPts hc hj0 hx')
  have hz := small_normalized b s C' hb hC' hI hL hs hK' hK2 τ hτ1 hτK hg hn
  filter_upwards [hz] with A hA
  have hu : σ A univ = 0 := by
    simpa [hA] using (hmass A).symm
  refine Measure.ext fun S _ ↦ ?_
  simpa using measure_mono_null (subset_univ S) hu

end NullSec
