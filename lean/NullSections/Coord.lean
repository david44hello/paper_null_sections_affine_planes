-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Core
public import NullSections.Grass.PermTransfer

/-!
# Planes as graphs over chosen coordinates

Every plane is a graph of a bounded matrix over some coordinates, the chart is Lipschitz, and null sections correspond.
-/

@[expose] public section

open MeasureTheory Set Metric Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NullSec

variable {ι κ I L M : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype L] [Fintype M]

variable {k m : ℕ}

/-- The coordinates of `x`, permuted by `π`, multiplied by `c`, and sorted into the two groups. -/
def crd (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m))) (c : ℝ) (x : E (k + m)) : κ ⊕ Fin m → ℝ :=
  Sum.elim (fun i ↦ c * x (π (Fin.castAdd m (e i)))) (fun a ↦ c * x (π (Fin.natAdd k a)))

/-- The two groups of coordinates, joined and permuted. -/
private def srt (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m))) : κ ⊕ Fin m ≃ Fin (k + m) :=
  ((Equiv.sumCongr e (Equiv.refl (Fin m))).trans finSumFinEquiv).trans π

/-- `crd` as a linear isomorphism. -/
private noncomputable def crdL (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m))) (c : ℝ)
    (hc : c ≠ 0) : E (k + m) ≃L[ℝ] (κ ⊕ Fin m → ℝ) :=
  ((WithLp.linearEquiv 2 ℝ (Fin (k + m) → ℝ)).trans
    ((LinearEquiv.funCongrLeft ℝ ℝ (srt e π)).trans
      (LinearEquiv.smulOfNeZero ℝ (κ ⊕ Fin m → ℝ) c hc))).toContinuousLinearEquiv

private theorem crdL_apply (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m))) (c : ℝ) (hc : c ≠ 0)
    (x : E (k + m)) : crdL e π c hc x = crd e π c x := by
  funext i
  cases i <;> rfl

private theorem coe_crdL (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m))) (c : ℝ) (hc : c ≠ 0) :
    (crdL e π c hc : E (k + m) → κ ⊕ Fin m → ℝ) = crd e π c :=
  funext (crdL_apply e π c hc)

/-- `P_A` as a linear map. -/
private noncomputable def PAlin (A : M → κ → ℝ) : (κ ⊕ M → ℝ) →ₗ[ℝ] (M → ℝ) where
  toFun := PA A
  map_add' x y := by
    funext a
    simp only [PA, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    funext a
    simp only [PA, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ by ring

private theorem PAlin_surjective (A : M → κ → ℝ) : Function.Surjective (PAlin A) := by
  intro w
  refine ⟨Sum.elim (fun _ ↦ 0) w, ?_⟩
  funext a
  simp [PAlin, PA]

theorem exists_planeOf (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m))) (A : Fin m → κ → ℝ) :
    ∃ V : Gr (k + m) k, ∀ x : E (k + m), x ∈ V.1 ↔ PA A (crd e π 1 x) = 0 := by
  let T : E (k + m) →ₗ[ℝ] (Fin m → ℝ) :=
    (PAlin A).comp (crdL e π 1 one_ne_zero).toLinearEquiv.toLinearMap
  have hT : ∀ x, T x = PA A (crd e π 1 x) := fun x ↦
    congrArg (PA A) (crdL_apply e π 1 one_ne_zero x)
  have hsurj : Function.Surjective T :=
    (PAlin_surjective A).comp (crdL e π 1 one_ne_zero).surjective
  have hdim : Module.finrank ℝ (LinearMap.ker T) = k := by
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin, finrank_euclideanSpace_fin] at h1
    omega
  exact ⟨⟨LinearMap.ker T, hdim⟩, fun x ↦ by rw [LinearMap.mem_ker, hT]⟩

/-- The plane that is the graph of `A` in the permuted coordinates. -/
noncomputable def planeOf (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m))) (A : Fin m → κ → ℝ) :
    Gr (k + m) k := (exists_planeOf e π A).choose

theorem mem_planeOf (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m))) (A : Fin m → κ → ℝ)
    (x : E (k + m)) : x ∈ (planeOf e π A).1 ↔ PA A (crd e π 1 x) = 0 :=
  (exists_planeOf e π A).choose_spec x

private theorem PA_crd_iff (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m))) (B : Fin m → Fin k → ℝ)
    (x : E (k + m)) : PA (fun a i ↦ B a (e i)) (crd e π 1 x) = 0 ↔
      ∀ a, x (π (Fin.natAdd k a)) = ∑ i, B a i * x (π (Fin.castAdd m i)) := by
  rw [funext_iff]
  refine forall_congr' fun a ↦ ?_
  simp only [PA, crd, Sum.elim_inl, Sum.elim_inr, one_mul, Pi.zero_apply, sub_eq_zero]
  rw [Equiv.sum_comp e fun i ↦ B a i * x (π (Fin.castAdd m i))]

private theorem eq_planeOf (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m))) (B : Fin m → Fin k → ℝ)
    (V : Gr (k + m) k) (h : ∀ x : E (k + m), x ∈ V.1 ↔
      ∀ a, x (π (Fin.natAdd k a)) = ∑ i, B a i * x (π (Fin.castAdd m i))) :
    V = planeOf e π (fun a i ↦ B a (e i)) := by
  refine Subtype.ext (SetLike.ext fun x ↦ ?_)
  rw [h x, mem_planeOf, PA_crd_iff]

/-- Two subspaces are close when each is close to the other on unit vectors. -/
private theorem norm_proj_sub_le {n : ℕ} (V W : Submodule ℝ (E n)) (ε : ℝ) (hε : 0 ≤ ε)
    (h1 : ∀ x ∈ V, ‖x - W.starProjection x‖ ≤ ε * ‖x‖)
    (h2 : ∀ x ∈ W, ‖x - V.starProjection x‖ ≤ ε * ‖x‖) :
    ‖V.starProjection - W.starProjection‖ ≤ 2 * ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  set u := z - W.starProjection z with hu
  set w := V.starProjection u with hw
  have hwV : w ∈ V := Submodule.starProjection_apply_mem V u
  have hsplit : (V.starProjection - W.starProjection) z =
      w - (W.starProjection z - V.starProjection (W.starProjection z)) := by
    rw [hw, hu, map_sub]
    change V.starProjection z - W.starProjection z = _
    abel
  have hb : ‖W.starProjection z - V.starProjection (W.starProjection z)‖ ≤ ε * ‖z‖ := by
    refine (h2 _ (Submodule.starProjection_apply_mem W z)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hε
    calc ‖W.starProjection z‖ ≤ ‖W.starProjection‖ * ‖z‖ := W.starProjection.le_opNorm z
      _ ≤ 1 * ‖z‖ := by gcongr; exact Submodule.starProjection_norm_le W
      _ = ‖z‖ := one_mul _
  have ha : ‖w‖ ≤ ε * ‖z‖ := by
    have h3 : inner ℝ w w = inner ℝ (w - W.starProjection w) z := by
      have h4 : inner ℝ (u - w) w = (0 : ℝ) := Submodule.starProjection_inner_eq_zero u w hwV
      have h5 : inner ℝ w w = inner ℝ u w := by
        rw [inner_sub_left] at h4
        linarith
      have h6 : inner ℝ u w = inner ℝ z w - inner ℝ (W.starProjection z) w := by
        rw [hu, inner_sub_left]
      rw [h5, h6, inner_sub_left, Submodule.inner_starProjection_left_eq_right (K := W) z w,
        real_inner_comm z w, real_inner_comm z (W.starProjection w)]
    rcases eq_or_ne w 0 with h0 | h0
    · rw [h0, norm_zero]; positivity
    · have h6 : ‖w‖ * ‖w‖ ≤ (ε * ‖z‖) * ‖w‖ := by
        rw [← real_inner_self_eq_norm_mul_norm, h3]
        calc inner ℝ (w - W.starProjection w) z ≤ ‖w - W.starProjection w‖ * ‖z‖ :=
              real_inner_le_norm _ _
          _ ≤ ε * ‖w‖ * ‖z‖ := by gcongr; exact h1 w hwV
          _ = _ := by ring
      exact le_of_mul_le_mul_right h6 (norm_pos_iff.2 h0)
  rw [hsplit]
  calc _ ≤ ‖w‖ + ‖W.starProjection z - V.starProjection (W.starProjection z)‖ := norm_sub_le _ _
    _ ≤ ε * ‖z‖ + ε * ‖z‖ := add_le_add ha hb
    _ = 2 * ε * ‖z‖ := by ring

/-- A point of a subspace that has a near point in `W` is near its projection to `W`. -/
private theorem sub_proj_le {n : ℕ} (W : Submodule ℝ (E n)) (x y : E n) (hy : y ∈ W) :
    ‖x - W.starProjection x‖ ≤ ‖x - y‖ := by
  have h1 : x - W.starProjection x = Wᗮ.starProjection (x - y) := by
    rw [Submodule.starProjection_orthogonal', map_sub]
    change _ = x - W.starProjection x - (y - W.starProjection y)
    rw [Submodule.starProjection_eq_self_iff.2 hy, sub_self, sub_zero]
  rw [h1]
  calc _ ≤ ‖Wᗮ.starProjection‖ * ‖x - y‖ := Wᗮ.starProjection.le_opNorm _
    _ ≤ 1 * ‖x - y‖ := by gcongr; exact Submodule.starProjection_norm_le _
    _ = _ := one_mul _

/-- Each point of one graph is near the point of the other graph over the same coordinates. -/
private theorem planeOf_near (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A B : Fin m → κ → ℝ) (x : E (k + m)), x ∈ (planeOf e π A).1 →
      ‖x - (planeOf e π B).1.starProjection x‖ ≤ C * ‖A - B‖ * ‖x‖ := by
  let L := crdL e π 1 one_ne_zero
  let S := (L.symm : (κ ⊕ Fin m → ℝ) →L[ℝ] E (k + m))
  let T := (L : E (k + m) →L[ℝ] (κ ⊕ Fin m → ℝ))
  refine ⟨‖S‖ * (dm κ * ‖T‖), by positivity, fun A B x hx ↦ ?_⟩
  set z := L x with hz
  have hzA : PA A z = 0 := by
    rw [hz, crdL_apply]
    exact (mem_planeOf e π A x).1 hx
  let w : κ ⊕ Fin m → ℝ := Sum.elim (fun i ↦ z (Sum.inl i)) (fun a ↦ ∑ i, B a i * z (Sum.inl i))
  have hy : L.symm w ∈ (planeOf e π B).1 := by
    rw [mem_planeOf, ← crdL_apply e π 1 one_ne_zero]
    change PA B (L (L.symm w)) = 0
    rw [ContinuousLinearEquiv.apply_symm_apply]
    funext a
    simp [PA, w]
  refine (sub_proj_le _ x _ hy).trans ?_
  have h1 : x - L.symm w = S (z - w) := by
    change x - L.symm w = L.symm (z - w)
    rw [map_sub, hz, ContinuousLinearEquiv.symm_apply_apply]
  have hz1 : ‖z‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
  have h2 : ‖z - w‖ ≤ dm κ * (‖A - B‖ * ‖z‖) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q ↦ ?_
    cases q with
    | inl i => simp only [w, Pi.sub_apply, Sum.elim_inl, sub_self, norm_zero]; positivity
    | inr a =>
      have h3 : z (Sum.inr a) = ∑ i, A a i * z (Sum.inl i) := by
        have := congrFun hzA a
        simp only [PA, Pi.zero_apply] at this
        linarith
      have h4 : (z - w) (Sum.inr a) = ∑ i, (A - B) a i * z (Sum.inl i) := by
        simp only [w, Pi.sub_apply, Sum.elim_inr, h3, sub_mul, Finset.sum_sub_distrib]
      rw [h4]
      refine (norm_sum_le _ _).trans ?_
      have h5 : ∀ i ∈ Finset.univ, ‖(A - B) a i * z (Sum.inl i)‖ ≤ ‖A - B‖ * ‖z‖ := fun i _ ↦ by
        rw [norm_mul]
        exact mul_le_mul ((norm_le_pi_norm ((A - B) a) i).trans (norm_le_pi_norm (A - B) a))
          (norm_le_pi_norm z _) (norm_nonneg _) (norm_nonneg _)
      simpa [dm] using Finset.sum_le_card_nsmul Finset.univ _ _ h5
  rw [h1]
  calc ‖S (z - w)‖ ≤ ‖S‖ * ‖z - w‖ := S.le_opNorm _
    _ ≤ ‖S‖ * (dm κ * (‖A - B‖ * (‖T‖ * ‖x‖))) := by gcongr; exact h2.trans (by gcongr)
    _ = _ := by ring

theorem lipschitz_planeOf (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m))) :
    ∃ C : ℝ≥0, LipschitzWith C (planeOf (m := m) e π) := by
  obtain ⟨C, hC, h⟩ := planeOf_near (m := m) e π
  refine ⟨⟨2 * C, by positivity⟩, LipschitzWith.of_dist_le_mul fun A B ↦ ?_⟩
  change dist (planeOf e π A).1.starProjection (planeOf e π B).1.starProjection ≤
    2 * C * dist A B
  rw [dist_eq_norm, dist_eq_norm]
  refine (norm_proj_sub_le _ _ (C * ‖A - B‖) (by positivity) (h A B) fun x hx ↦ ?_).trans
    (by rw [mul_assoc])
  rw [← norm_sub_rev B A]
  exact h B A x hx

theorem exists_eq_planeOf (e : κ ≃ Fin k) (V : Gr (k + m) k) :
    ∃ π, ∃ A ∈ closedBall (0 : Fin m → κ → ℝ) 1, V = planeOf e π A := by
  obtain ⟨π, B, hB, h⟩ := Grass.exists_chart V
  refine ⟨π, fun a i ↦ B a (e i), ?_, eq_planeOf e π B V h⟩
  rw [mem_closedBall_zero_iff]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a ↦
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ hB a (e i)

/-- Renaming the columns preserves the volume. -/
private theorem mp_reindex (e : κ ≃ Fin k) :
    MeasurePreserving (fun (B : Fin m → Fin k → ℝ) (a : Fin m) (i : κ) ↦ B a (e i)) := by
  have h1 : MeasurePreserving (fun (v : Fin k → ℝ) (i : κ) ↦ v (e i)) := by
    have h2 := volume_measurePreserving_piCongrLeft (fun _ : κ ↦ ℝ) e.symm
    have h3 : (MeasurableEquiv.piCongrLeft (fun _ : κ ↦ ℝ) e.symm : (Fin k → ℝ) → κ → ℝ) =
        fun v i ↦ v (e i) := by
      funext v i
      obtain ⟨l, rfl⟩ := e.symm.surjective i
      rw [MeasurableEquiv.piCongrLeft_apply_apply, Equiv.apply_symm_apply]
    rwa [h3] at h2
  exact volume_preserving_pi fun _ : Fin m ↦ h1

theorem ae_of_planeOf (e : κ ≃ Fin k) (S : Set (Gr (k + m) k))
    (h : ∀ π, ∀ᵐ A ∂(volume.restrict (closedBall (0 : Fin m → κ → ℝ) 1)), planeOf e π A ∈ S) :
    ∀ᵐ V ∂grassmannian (k + m) k (Nat.le_add_right k m), V ∈ S := by
  have hN : ∀ π, volume ({B : Fin m → Fin k → ℝ | planeOf e π (fun a i ↦ B a (e i)) ∉ S} ∩
      {B | ∀ a i, |B a i| ≤ 1}) = 0 := by
    intro π
    have h1 := (ae_restrict_iff' measurableSet_closedBall).1 (h π)
    rw [ae_iff] at h1
    refine measure_mono_null ?_ ((mp_reindex (m := m) e).quasiMeasurePreserving.preimage_null h1)
    rintro B ⟨hB1, hB2⟩ hB3
    refine hB1 (hB3 ?_)
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a ↦
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ hB2 a (e i)
  filter_upwards [Grass.ae_chart _ hN] with V hV
  obtain ⟨π, B, -, hBN, hg⟩ := hV
  rw [eq_planeOf e π B V hg]
  exact not_not.1 hBN

theorem dimH_le_of_planeOf (e : κ ≃ Fin k) (S : Set (Gr (k + m) k)) (b : ℝ≥0∞)
    (h : ∀ π, dimH {A | A ∈ closedBall (0 : Fin m → κ → ℝ) 1 ∧ planeOf e π A ∈ S} ≤ b) :
    dimH S ≤ b := by
  have hsub : S ⊆ ⋃ π, planeOf e π ''
      {A | A ∈ closedBall (0 : Fin m → κ → ℝ) 1 ∧ planeOf e π A ∈ S} := by
    intro V hV
    obtain ⟨π, A, hA, rfl⟩ := exists_eq_planeOf e V
    exact mem_iUnion.2 ⟨π, A, ⟨hA, hV⟩, rfl⟩
  refine (dimH_mono hsub).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun π ↦ ?_
  obtain ⟨C, hC⟩ := lipschitz_planeOf (m := m) e π
  exact (hC.dimH_image_le _).trans (h π)

theorem isCompact_crd (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m))) (c : ℝ)
    {K : Set (E (k + m))} (hK : IsCompact K) : IsCompact (crd e π c '' K) := by
  refine hK.image (continuous_pi fun i ↦ ?_)
  cases i <;> simp only [crd, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

theorem dimH_crd (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m))) (c : ℝ) (hc : c ≠ 0)
    (S : Set (E (k + m))) : dimH (crd e π c '' S) = dimH S := by
  rw [← coe_crdL e π c hc]
  exact (crdL e π c hc).dimH_image S

theorem injective_crd (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m))) (c : ℝ) (hc : c ≠ 0) :
    Function.Injective (crd (m := m) e π c) := by
  rw [← coe_crdL e π c hc]
  exact (crdL e π c hc).injective

/-- A linear isomorphism keeps the sets of Hausdorff measure zero. -/
private theorem hausdorff_null_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] (L : X ≃L[ℝ] Y) (d : ℝ) (hd : 0 ≤ d) (S : Set X) :
    μH[d] (L '' S) = 0 ↔ μH[d] S = 0 := by
  constructor
  · intro h
    have h1 := (L.symm : Y →L[ℝ] X).lipschitz.hausdorffMeasure_image_le hd (L '' S)
    have h2 : (L.symm : Y →L[ℝ] X) '' (L '' S) = S := L.symm_image_image S
    rw [h, mul_zero, h2] at h1
    exact le_antisymm h1 bot_le
  · intro h
    have h1 := (L : X →L[ℝ] Y).lipschitz.hausdorffMeasure_image_le hd S
    rw [h, mul_zero] at h1
    exact le_antisymm h1 bot_le

private theorem PA_crd_smul (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m))) (c : ℝ)
    (A : Fin m → κ → ℝ) (x : E (k + m)) : PA A (crd e π c x) = c • PA A (crd e π 1 x) := by
  funext a
  simp only [PA, crd, Sum.elim_inl, Sum.elim_inr, one_mul, Pi.smul_apply, smul_eq_mul, mul_sub,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The section corresponds to the section in the new coordinates. -/
private theorem crd_section (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m))) (c : ℝ) (hc : c ≠ 0)
    (K : Set (E (k + m))) (A : Fin m → κ → ℝ) (x : E (k + m)) :
    {z | z ∈ crd e π c '' K ∧ PA A z = PA A (crd e π c x)} =
      crd e π c '' planeSection K (planeOf e π A).1 x := by
  have key : ∀ y : E (k + m), PA A (crd e π c y) = PA A (crd e π c x) ↔
      y - x ∈ (planeOf e π A).1 := fun y ↦ by
    have h1 : crd e π 1 (y - x) = crd e π 1 y - crd e π 1 x := by
      rw [← coe_crdL e π 1 one_ne_zero, map_sub]
    rw [mem_planeOf, h1, PA_sub, sub_eq_zero, PA_crd_smul, PA_crd_smul e π c A x]
    exact (smul_right_injective _ hc).eq_iff
  ext z
  constructor
  · rintro ⟨⟨y, hyK, rfl⟩, hy⟩
    exact ⟨y, ⟨hyK, y - x, (key y).1 hy, by simp⟩, rfl⟩
  · rintro ⟨y, ⟨hyK, v, hv, rfl⟩, rfl⟩
    exact ⟨⟨_, hyK, rfl⟩, (key _).2 (by simpa using hv)⟩

theorem mem_nullSet_iff (e : κ ≃ Fin k) (π : Equiv.Perm (Fin (k + m))) (c : ℝ) (hc : c ≠ 0)
    (j : ℕ) (K : Set (E (k + m))) (A : Fin m → κ → ℝ) (x : E (k + m)) :
    x ∈ nullSet j K (planeOf e π A).1 ↔ crd e π c x ∈ nullPts j (crd e π c '' K) A := by
  have h1 := hausdorff_null_iff (crdL (m := m) e π c hc) j (Nat.cast_nonneg j)
    (planeSection K (planeOf e π A).1 x)
  rw [coe_crdL] at h1
  change (x ∈ K ∧ _) ↔ (crd e π c x ∈ crd e π c '' K ∧ _)
  rw [crd_section e π c hc, h1, (injective_crd e π c hc).mem_set_image]

end NullSec
