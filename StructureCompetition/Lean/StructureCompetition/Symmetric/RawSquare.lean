module

public import StructureCompetition.Symmetric.Spare

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter Matrix
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- In the square case linear independence is equivalent to a nonzero determinant. -/
lemma raw_square_det_iff (P : Raw 𝕜 n n) :
    LinearIndependent 𝕜 (fun i => (P i).2) ↔ (frame P).det ≠ 0 := by
  change LinearIndependent 𝕜 (frame P).col ↔ _
  rw [linearIndependent_col_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

lemma raw_square_frame_continuous : Continuous (frame (𝕜 := 𝕜) (n := n) (m := n)) :=
  continuous_matrix fun i j => (continuous_apply i).comp (continuous_snd.comp (continuous_apply j))

private noncomputable def dualColumn (P : Raw 𝕜 n n) (i : Fin n) : Fin n → 𝕜 :=
  star ((frame P)⁻¹ i)

private lemma dualColumn_dot {P : Raw 𝕜 n n} (h : (frame P).det ≠ 0) (i j : Fin n) :
    star (dualColumn P i) ⬝ᵥ (P j).2 = if i = j then 1 else 0 := by
  rw [dualColumn, star_star]
  change ((frame P)⁻¹ * frame P) i j = _
  rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.one_apply]

private lemma atom_dualColumn {P : Raw 𝕜 n n} (h : (frame P).det ≠ 0)
    (i j : Fin n) (a : ℝ) :
    (a • rankOne (P j).2).1 *ᵥ dualColumn P i =
      if i = j then (a : 𝕜) • (P j).2 else 0 := by
  rw [coe_smul, smul_mulVec, rankOne_mulVec, Matrix.star_dotProduct, dualColumn_dot h]
  split <;> simp

private noncomputable def partialRaw (s : Finset (Fin n)) (P : Raw 𝕜 n n) : HermMat 𝕜 n :=
  ∑ j ∈ s, (collapse P j).1

private lemma continuous_partialRaw (s : Finset (Fin n)) :
    Continuous (partialRaw (𝕜 := 𝕜) s) :=
  continuous_finsetSum s fun j _ =>
    continuous_subtypeVal.comp ((continuous_apply j).comp continuous_collapse)

private lemma partialRaw_dualColumn {P : Raw 𝕜 n n} (h : (frame P).det ≠ 0)
    (s : Finset (Fin n)) (i : Fin n) :
    (partialRaw s P).1 *ᵥ dualColumn P i =
      if i ∈ s then ((P i).1 : 𝕜) • (P i).2 else 0 := by
  simp only [partialRaw, coe_sum, sum_mulVec, collapse, mkAtom_coe, atom_dualColumn h,
    Finset.sum_ite_eq]

private lemma residual_dualColumn {P : Raw 𝕜 n n} (h : (frame P).det ≠ 0)
    {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) :
    (rawMap P - partialRaw s P).1 *ᵥ dualColumn P i = ((P i).1 : 𝕜) • (P i).2 := by
  change (partialRaw Finset.univ P - partialRaw s P).1 *ᵥ _ = _
  simp only [coe_sub, sub_mulVec, partialRaw_dualColumn h, Finset.mem_univ, ite_true, hi,
    ite_false, sub_zero]

private lemma residual_pivotValue {P : Raw 𝕜 n n} (h : (frame P).det ≠ 0)
    {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) :
    pivotValue (dualColumn P i) (rawMap P - partialRaw s P) = (P i).1 := by
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [pivotValue_coe, residual_dualColumn h hi, dotProduct_smul, dualColumn_dot h]
  simp

private lemma partialRaw_update (s : Finset (Fin n)) {i : Fin n} (hi : i ∉ s)
    (Q : Raw 𝕜 n n) (p : ℝ × (Fin n → 𝕜)) :
    partialRaw (insert i s) (Function.update Q i p) =
      (mkAtom p.1 p.2).1 + partialRaw s Q := by
  rw [partialRaw, Finset.sum_insert hi, partialRaw]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j hj => ?_)
  · simp only [collapse, Function.update_self]
  · have hji : j ≠ i := by rintro rfl; exact hi hj
    simp only [collapse, Function.update_of_ne hji]

/-- If the other dual columns are in the kernel then the final column can
be held fixed. Only its scalar weight must be changed. -/
private lemma residual_one_column {P : Raw 𝕜 n n} (h : (frame P).det ≠ 0)
    (R : HermMat 𝕜 n) (k : Fin n)
    (hR : ∀ j, j ≠ k → R.1 *ᵥ dualColumn P j = 0) :
    R = pivotValue (dualColumn P k) R • rankOne (P k).2 := by
  let d := pivotValue (dualColumn P k) R
  let Z := R - d • rankOne (P k).2
  have hZ (j : Fin n) (hj : j ≠ k) : Z.1 *ᵥ dualColumn P j = 0 := by
    dsimp only [Z]
    rw [coe_sub, sub_mulVec, hR j hj, atom_dualColumn h]
    simp [hj]
  have hkill (i j : Fin n) : star (dualColumn P i) ⬝ᵥ Z.1 *ᵥ dualColumn P j = 0 := by
    by_cases hj : j = k
    · subst j
      by_cases hi : i = k
      · subst i
        dsimp only [Z]
        rw [coe_sub, sub_mulVec, atom_dualColumn h, dotProduct_sub, ← pivotValue_coe,
          show (if k = k then (d : 𝕜) • (P k).2 else 0) = (d : 𝕜) • (P k).2 by simp,
          dotProduct_smul, dualColumn_dot h]
        simp [d]
      · rw [← Z.2.star_dotProduct_mulVec_comm, hZ i hi, dotProduct_zero, star_zero]
    · rw [hZ j hj, dotProduct_zero]
  let F := frame P
  have hm : F⁻¹ * Z.1 * F⁻¹ᴴ = 0 := by
    ext i j
    have hij := hkill i j
    rw [dualColumn, star_star, dotProduct_mulVec] at hij
    exact hij
  have he : F * (F⁻¹ * Z.1 * F⁻¹ᴴ) * Fᴴ = Z.1 := by
    have hu := isUnit_iff_ne_zero.mpr h
    rw [← Matrix.mul_assoc F, mul_nonsing_inv_cancel_left _ _ hu, Matrix.mul_assoc,
      ← conjTranspose_mul, mul_nonsing_inv _ hu, conjTranspose_one, Matrix.mul_one]
  rw [hm, Matrix.mul_zero, Matrix.zero_mul] at he
  exact sub_eq_zero.mp (show Z = 0 from HermMat.ext he.symm)

/-- A normalized pivot in uncollapsed coordinates. -/
private noncomputable def rawPivot (u : Fin n → 𝕜) (Y : HermMat 𝕜 n) : ℝ × (Fin n → 𝕜) :=
  (pivotValue u Y, (pivotValue u Y : 𝕜)⁻¹ • (Y.1 *ᵥ u))

private lemma rawPivot_continuousAt {u : Fin n → 𝕜} {Y : HermMat 𝕜 n}
    (h : pivotValue u Y ≠ 0) : ContinuousAt (rawPivot u) Y := by
  have hc : Continuous (fun A : HermMat 𝕜 n => (pivotValue u A : 𝕜)) :=
    RCLike.continuous_ofReal.comp (continuous_pivotValue u)
  have hv : Continuous (fun A : HermMat 𝕜 n => A.1 *ᵥ u) :=
    continuous_subtypeVal.matrix_mulVec continuous_const
  have hne : (pivotValue u Y : 𝕜) ≠ 0 := by exact_mod_cast h
  exact (continuous_pivotValue u).continuousAt.prodMk
    ((hc.continuousAt.inv₀ hne).smul hv.continuousAt)

private lemma rawPivot_mkAtom (u : Fin n → 𝕜) (Y : HermMat 𝕜 n) :
    (mkAtom (rawPivot u Y).1 (rawPivot u Y).2).1 = (pivot u Y).1 := by
  rw [rawPivot, pivot, mkAtom_coe, mkAtom_coe]
  simp only [rankOne_smul, smul_smul, norm_inv, RCLike.norm_ofReal, inv_pow, sq_abs]
  congr 1
  by_cases h : pivotValue u Y = 0
  · simp [h]
  field_simp

private lemma rawPivot_residual {P : Raw 𝕜 n n} (h : (frame P).det ≠ 0)
    {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (ha : (P i).1 ≠ 0) :
    rawPivot (dualColumn P i) (rawMap P - partialRaw s P) = P i := by
  have hne : ((P i).1 : 𝕜) ≠ 0 := by exact_mod_cast ha
  rw [rawPivot, residual_pivotValue h hi, residual_dualColumn h hi, inv_smul_smul₀ hne]

/-- Eliminate the active columns, keeping annihilation of all previously
treated dual vectors. The local lifting is continuous at the base output. -/
private lemma active_section (P : Raw 𝕜 n n) (h : (frame P).det ≠ 0)
    (s : Finset (Fin n)) (ha : ∀ i ∈ s, (P i).1 ≠ 0) :
    ∃ f : HermMat 𝕜 n → Raw 𝕜 n n, ContinuousAt f (rawMap P) ∧ f (rawMap P) = P ∧
      ∀ᶠ Y in 𝓝 (rawMap P), ∀ j ∈ s, (Y - partialRaw s (f Y)).1 *ᵥ dualColumn P j = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => P, continuousAt_const, rfl, Eventually.of_forall fun Y => by simp⟩
  | @insert i s hi ih =>
    have hai := ha i (Finset.mem_insert_self _ _)
    obtain ⟨g, hg, hg0, hg'⟩ := ih fun j hj => ha j (Finset.mem_insert_of_mem hj)
    let R := fun Y : HermMat 𝕜 n => Y - partialRaw s (g Y)
    have hc : ContinuousAt R (rawMap P) :=
      continuousAt_id.sub ((continuous_partialRaw s).continuousAt.comp hg)
    have h0 : R (rawMap P) = rawMap P - partialRaw s P := by simp only [R, hg0]
    let u := dualColumn P i
    have hd : pivotValue u (R (rawMap P)) ≠ 0 := by
      rw [h0, residual_pivotValue h hi]
      exact hai
    let f := fun Y => Function.update (g Y) i (rawPivot u (R Y))
    refine ⟨f, ?_, ?_, ?_⟩
    · exact (continuous_update i).continuousAt.comp
        (hg.prodMk ((rawPivot_continuousAt hd).comp hc))
    · dsimp only [f]
      rw [h0, rawPivot_residual h hi hai, hg0, Function.update_eq_self]
    · have hev := ((continuous_pivotValue u).continuousAt.comp hc).eventually_ne hd
      filter_upwards [hev, hg'] with Y hy hy' j hj
      have he : Y - partialRaw (insert i s) (f Y) = R Y - (pivot u (R Y)).1 := by
        dsimp only [R, f]
        rw [partialRaw_update s hi, rawPivot_mkAtom]
        abel
      rw [he, coe_sub, sub_mulVec, pivot_apply]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · have hd' : (pivotValue u (R Y) : 𝕜) ≠ 0 := by
          change pivotValue u (R Y) ≠ 0 at hy
          exact_mod_cast hy
        rw [← pivotValue_coe, inv_mul_cancel₀ hd', one_smul, sub_self]
      · have hkill : (R Y).1 *ᵥ dualColumn P j = 0 := hy' j hj
        simp [hkill]

/-- Square raw coordinates have a local lift through every independent
frame with at most one zero coefficient. The designated column k, which
may or may not have weight zero, keeps its original direction. -/
theorem raw_square_local_section {P : Raw 𝕜 n n}
    (hind : LinearIndependent 𝕜 (fun i => (P i).2)) (k : Fin n)
    (ha : ∀ j, j ≠ k → (P j).1 ≠ 0) :
    ∃ f : HermMat 𝕜 n → Raw 𝕜 n n, ContinuousAt f (rawMap P) ∧ f (rawMap P) = P ∧
      (∀ Y, (f Y k).2 = (P k).2) ∧ ∀ᶠ Y in 𝓝 (rawMap P), rawMap (f Y) = Y := by
  have h := (raw_square_det_iff P).mp hind
  let s := Finset.univ.erase k
  have hk : k ∉ s := Finset.notMem_erase _ _
  obtain ⟨g, hg, hg0, hg'⟩ := active_section P h s fun j hj => ha j (Finset.mem_erase.mp hj).1
  let R := fun Y : HermMat 𝕜 n => Y - partialRaw s (g Y)
  have hc : ContinuousAt R (rawMap P) :=
    continuousAt_id.sub ((continuous_partialRaw s).continuousAt.comp hg)
  let b := fun Y => pivotValue (dualColumn P k) (R Y)
  let f := fun Y => Function.update (g Y) k (b Y, (P k).2)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · exact (continuous_update k).continuousAt.comp
      (hg.prodMk (((continuous_pivotValue _).continuousAt.comp hc).prodMk continuousAt_const))
  · have hb : b (rawMap P) = (P k).1 := by
      dsimp only [b, R]
      rw [hg0, residual_pivotValue h hk]
    dsimp only [f]
    rw [hg0, hb, Prod.mk.eta, Function.update_eq_self]
  · exact fun Y => by simp only [f, Function.update_self]
  · filter_upwards [hg'] with Y hY
    have hm : R Y = b Y • rankOne (P k).2 :=
      residual_one_column h (R Y) k fun j hj => hY j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    change partialRaw Finset.univ (f Y) = Y
    have he : (Finset.univ : Finset (Fin n)) = insert k s :=
      (Finset.insert_erase (Finset.mem_univ k)).symm
    rw [he, partialRaw_update s hk, mkAtom_coe]
    exact (sub_eq_iff_eq_add.mp hm).symm

theorem raw_square_open {P : Raw 𝕜 n n} (hind : LinearIndependent 𝕜 (fun i => (P i).2))
    (hone : ∃ k, ∀ j, j ≠ k → (P j).1 ≠ 0) : P ∈ openLocus rawMap := by
  obtain ⟨k,ha⟩ := hone
  obtain ⟨f,hf,hf0,-,he⟩ := raw_square_local_section hind k ha
  intro U hU
  have hu : ∀ᶠ Y in 𝓝 (rawMap P), f Y ∈ U := hf.preimage_mem_nhds (by rwa [hf0])
  apply mem_nhdsWithin_of_mem_nhds
  filter_upwards [hu, he] with Y hy hy' using ⟨f Y, hy, hy'⟩

/-- The one exceptional weight may cross zero inside the robust open set. -/
theorem raw_square_robust {P : Raw 𝕜 n n} (hind : LinearIndependent 𝕜 (fun i => (P i).2))
    (hone : ∃ k, ∀ j, j ≠ k → (P j).1 ≠ 0) : P ∈ robustLocus rawMap := by
  obtain ⟨k,ha⟩ := hone
  have hd : ∀ᶠ Q in 𝓝 P, (frame Q).det ≠ 0 :=
    raw_square_frame_continuous.matrix_det.continuousAt.eventually_ne
      ((raw_square_det_iff P).mp hind)
  have hw : ∀ᶠ Q in 𝓝 P, ∀ j, j ≠ k → (Q j).1 ≠ 0 := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j = k
    · exact Eventually.of_forall fun Q h => (h hj).elim
    · have hne : ∀ᶠ Q in 𝓝 P, (Q j).1 ≠ 0 :=
        (continuous_fst.comp (continuous_apply j)).continuousAt.eventually_ne (ha j hj)
      exact hne.mono fun _ h _ => h
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hd, hw] with Q hd' hw' using
    raw_square_open ((raw_square_det_iff Q).mpr hd') ⟨k,hw'⟩

end StructureCompetition.RankOneAtom
