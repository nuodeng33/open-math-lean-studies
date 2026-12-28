module

public import StructureCompetition.Symmetric.Theorem1

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

open Matrix

/-- Hermitian elimination at a fixed vector. -/
noncomputable def pivotValue (u : Fin n → 𝕜) (Y : HermMat 𝕜 n) : ℝ :=
  RCLike.re (star u ⬝ᵥ Y.val *ᵥ u)

noncomputable def pivot (u : Fin n → 𝕜) (Y : HermMat 𝕜 n) : RankOneAtom 𝕜 n :=
  mkAtom (pivotValue u Y)⁻¹ (Y.val *ᵥ u)

lemma pivotValue_coe (u : Fin n → 𝕜) (Y : HermMat 𝕜 n) :
    (pivotValue u Y : 𝕜) = star u ⬝ᵥ Y.val *ᵥ u :=
  RCLike.conj_eq_iff_re.mp (Y.2.star_dotProduct_mulVec_comm u u)

lemma continuous_pivotValue (u : Fin n → 𝕜) :
    Continuous (pivotValue (𝕜 := 𝕜) u) := by
  exact RCLike.continuous_re.comp (continuous_const.dotProduct
    (continuous_subtypeVal.matrix_mulVec continuous_const))

lemma pivot_continuousAt {u : Fin n → 𝕜} {Y : HermMat 𝕜 n} (h : pivotValue u Y ≠ 0) :
    ContinuousAt (pivot u) Y := by
  exact continuous_mkAtom.continuousAt.comp
    (((continuous_pivotValue u).continuousAt.inv₀ h).prodMk_nhds
      (continuous_subtypeVal.matrix_mulVec continuous_const).continuousAt)

lemma pivot_apply (u x : Fin n → 𝕜) (Y : HermMat 𝕜 n) :
    (pivot u Y).1.1 *ᵥ x =
      ((pivotValue u Y : 𝕜)⁻¹ * (star u ⬝ᵥ Y.1 *ᵥ x)) • (Y.1 *ᵥ u) := by
  rw [pivot, mkAtom_coe, coe_smul, smul_mulVec, rankOne_mulVec, star_mulVec,
    Y.2.eq, ← dotProduct_mulVec, RCLike.ofReal_inv, smul_smul]

lemma pivot_rank_drop {u : Fin n → 𝕜} {Y : HermMat 𝕜 n} (h : pivotValue u Y ≠ 0) :
    Matrix.rank (Y - (pivot u Y).val).val < Matrix.rank Y.val := by
  let R := Y - (pivot u Y).val
  have hu : (pivotValue u Y : 𝕜) ≠ 0 := by exact_mod_cast h
  have hsub : Y.1.mulVecLin.ker < R.1.mulVecLin.ker := by
    constructor
    · intro x hx
      change Y.1 *ᵥ x = 0 at hx
      change (Y - (pivot u Y).1).1 *ᵥ x = 0
      rw [coe_sub, sub_mulVec, pivot_apply, hx]
      simp
    · intro hs
      have hv : u ∈ R.1.mulVecLin.ker := by
        change (Y - (pivot u Y).1).1 *ᵥ u = 0
        rw [coe_sub, sub_mulVec, pivot_apply, ← pivotValue_coe, inv_mul_cancel₀ hu, one_smul, sub_self]
      have hz : Y.1 *ᵥ u = 0 := hs hv
      apply hu
      rw [pivotValue_coe, hz, dotProduct_zero]
  have hf := Y.1.mulVecLin.finrank_range_add_finrank_ker
  have hg := R.1.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin] at hf hg
  have := Submodule.finrank_lt_finrank_of_lt hsub
  change R.1.rank < Y.1.rank
  omega

lemma rank_zero_herm (Y : HermMat 𝕜 n) (h : Matrix.rank Y.1 = 0) : Y = 0 := by
  have hy : Y ∈ Set.range (effMap 𝕜 n 0) := by
    rw [range_effMap_eq_rankLocus]; exact h.le
  obtain ⟨A,rfl⟩ := hy
  simp [effMap]

lemma pivot_recovers_atom (A : RankOneAtom 𝕜 n) (u : Fin n → 𝕜) (hu : A.1.1 *ᵥ u ≠ 0) :
    pivotValue u A.1 ≠ 0 ∧ pivot u A.1 = A := by
  have ha : A ≠ 0 := by rintro rfl; simp at hu
  obtain ⟨v, -, he⟩ := exists_atomDir ha
  have h : pivotValue u A.1 ≠ 0 := by
    intro hz
    have hc := pivotValue_coe u A.1
    rw [hz, RCLike.ofReal_zero, he, coe_smul, smul_mulVec, rankOne_mulVec,
      dotProduct_smul, dotProduct_smul, Matrix.star_dotProduct u v] at hc
    rw [he, coe_smul, smul_mulVec, rankOne_mulVec] at hu
    rcases mul_eq_zero.mp hc.symm with h | h
    · simp [h] at hu
    rcases mul_eq_zero.mp h with h | h
    · simp [h] at hu
    · simp only [star_eq_zero] at h
      simp [h] at hu
  have hd := pivot_rank_drop h
  have hle := A.2
  exact ⟨h, Subtype.ext (sub_eq_zero.mp (rank_zero_herm _ (by omega))).symm⟩

/-- Separate a rank-one head from the tail by a vector annihilating the latter. -/
theorem separating_pivot (A : RankOneAtom 𝕜 n) (T : HermMat 𝕜 n)
    (hr : Matrix.rank T.1 < Matrix.rank (A.1 + T).1) :
    ∃ u, pivotValue u (A.1 + T) ≠ 0 ∧ pivot u (A.1 + T) = A := by
  have hnot : ¬ T.1.mulVecLin.ker ≤ (A.1 + T).1.mulVecLin.ker := by
    intro h
    have hf := T.1.mulVecLin.finrank_range_add_finrank_ker
    have hg := (A.1 + T).1.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin] at hf hg
    have := Submodule.finrank_mono h
    omega
  obtain ⟨u,hu,hn⟩ := Set.not_subset.mp hnot
  change T.1 *ᵥ u = 0 at hu
  have he : (A.1 + T).1 *ᵥ u = A.1.1 *ᵥ u := by rw [coe_add, add_mulVec, hu, add_zero]
  change (A.1 + T).1 *ᵥ u ≠ 0 at hn
  rw [he] at hn
  refine ⟨u, ?_⟩
  simpa only [pivot, pivotValue, he] using pivot_recovers_atom A u hn

lemma effMap_succ (A : Fin (m+1) → RankOneAtom 𝕜 n) :
    effMap 𝕜 n (m+1) A = (A 0).1 + effMap 𝕜 n m (Fin.tail A) := by
  unfold effMap
  rw [Fin.sum_univ_succ]
  rfl

lemma effMap_rank_le (A : Fin m → RankOneAtom 𝕜 n) : (effMap 𝕜 n m A).1.rank ≤ m := by
  have he : effMap 𝕜 n m A ∈ Set.range (effMap 𝕜 n m) := ⟨A,rfl⟩
  rw [range_effMap_eq_rankLocus] at he
  exact he

/-- Local lifting by elimination. No choices of eigenvectors varying with Z,
and no differentiable manifold structure on the rank stratum, are required. -/
theorem local_section (A : Fin m → RankOneAtom 𝕜 n)
    (hr : (effMap 𝕜 n m A).1.rank = m) :
    ∃ f : HermMat 𝕜 n → Fin m → RankOneAtom 𝕜 n,
      ContinuousAt f (effMap 𝕜 n m A) ∧ f (effMap 𝕜 n m A) = A ∧
      ∀ᶠ Z in 𝓝 (effMap 𝕜 n m A), Z.1.rank ≤ m → effMap 𝕜 n m (f Z) = Z := by
  induction m with
  | zero =>
    refine ⟨fun _ => A, continuousAt_const, rfl, Eventually.of_forall fun Z hZ => ?_⟩
    rw [rank_zero_herm Z (by omega), rank_zero_herm _ hr]
  | succ m ih =>
    let T := effMap 𝕜 n m (Fin.tail A)
    let Y := effMap 𝕜 n (m+1) A
    have hsum : Y = (A 0).1 + T := effMap_succ A
    have hle : T.1.rank ≤ m := effMap_rank_le _
    have hlt : T.1.rank < ((A 0).1 + T).1.rank := by rw [← hsum]; exact hle.trans_lt hr.ge
    obtain ⟨u,hu,ha⟩ := separating_pivot (A 0) T hlt
    rw [← hsum] at hu ha
    have hT : T.1.rank = m := by
      have hadd := rank_add_le_herm (A 0).1 T
      rw [← hsum] at hadd
      have h1 := (A 0).2
      change Y.1.rank = m+1 at hr
      omega
    obtain ⟨g,hg,hg0,hg'⟩ := ih (Fin.tail A) hT
    let R := fun Z : HermMat 𝕜 n => Z - (pivot u Z).1
    have hR : R Y = T := by dsimp only [R]; rw [ha, hsum, add_sub_cancel_left]
    have hc : Tendsto R (𝓝 Y) (𝓝 T) := by
      rw [← hR]
      exact tendsto_id.sub (continuous_subtypeVal.continuousAt.tendsto.comp (pivot_continuousAt hu))
    let f : HermMat 𝕜 n → Fin (m+1) → RankOneAtom 𝕜 n :=
      fun Z => Fin.cons (pivot u Z) (g (R Z))
    refine ⟨f, ?_, ?_, ?_⟩
    · apply tendsto_pi_nhds.mpr
      intro i
      cases i using Fin.cases with
      | zero => simp only [f, Fin.cons_zero]; exact pivot_continuousAt hu
      | succ j =>
        simp only [f, Fin.cons_succ]
        change g T = Fin.tail A at hg0
        have hh : Tendsto (fun Z => g (R Z)) (𝓝 Y) (𝓝 (g (R Y))) := by
          rw [hR]; exact hg.tendsto.comp hc
        exact tendsto_pi_nhds.mp hh j
    · change Fin.cons (pivot u Y) (g (R Y)) = A
      rw [ha, hR, show g T = Fin.tail A from hg0, Fin.cons_self_tail]
    · have hn : ∀ᶠ Z in 𝓝 Y, pivotValue u Z ≠ 0 :=
        (continuous_pivotValue u).continuousAt.eventually_ne hu
      filter_upwards [hn, hc.eventually hg'] with Z hz he hZ
      have hrz : (R Z).1.rank ≤ m := Nat.le_of_lt_succ ((pivot_rank_drop hz).trans_le hZ)
      rw [effMap_succ]
      have hf : Fin.tail (f Z) = g (R Z) := by funext i; simp [Fin.tail, f]
      rw [hf, he hrz]
      simp [f, R]

theorem full_rank_open {A : Fin m → RankOneAtom 𝕜 n}
    (hr : (effMap 𝕜 n m A).1.rank = m) : A ∈ openLocus (effMap 𝕜 n m) := by
  obtain ⟨f,hf,hA,he⟩ := local_section A hr
  intro U hU
  rw [closure_range_effMap]
  have hu : ∀ᶠ Z in 𝓝 (effMap 𝕜 n m A), f Z ∈ U :=
    hf.preimage_mem_nhds (by rwa [hA])
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hu.and he), self_mem_nhdsWithin]
    with Z hz hrz using ⟨f Z,hz.1,hz.2 hrz⟩

theorem robust_iff_full_rank (h2 : 2 ≤ m) (hm : m ≤ n) (A : Fin m → RankOneAtom 𝕜 n) :
    A ∈ robustLocus (effMap 𝕜 n m) ↔ (effMap 𝕜 n m A).1.rank = m := by
  refine ⟨robust_full_rank h2 hm, fun h => ?_⟩
  let U := effMap 𝕜 n m ⁻¹' (rankLocus 𝕜 n (m - 1))ᶜ
  have hu : IsOpen U := (isClosed_rankLocus (m-1)).isOpen_compl.preimage (continuous_effMap m)
  have ha : A ∈ U := by change ¬ (effMap 𝕜 n m A).1.rank ≤ m - 1; omega
  refine interior_maximal ?_ hu ha
  intro B hb
  change ¬ (effMap 𝕜 n m B).1.rank ≤ m - 1 at hb
  exact full_rank_open (le_antisymm (effMap_rank_le B) (by omega))

theorem robust_count_closure (h2 : 2 ≤ m) (hm : m ≤ n) {p : ℕ} (hp : p ≤ m) :
    closure (effMap 𝕜 n m '' {A | A ∈ robustLocus (effMap 𝕜 n m) ∧
      (Finset.univ.filter fun i => 0 < atomTrace (A i)).card = p}) = sigLocus 𝕜 n m p := by
  simp_rw [robust_iff_full_rank h2 hm]
  exact closure_fullCount_image hp hm

end StructureCompetition.RankOneAtom
