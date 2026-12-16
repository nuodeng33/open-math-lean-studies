import MAISO4Fresh
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # MAIS-O4 Proposition 2: arbitrary dimensions and feasible coherence cap
No stationarity, general-position condition, or preselected dependence
direction is assumed. -/
open MeasureTheory Set
open scoped BigOperators Classical Topology
namespace MAIS.O4.Rank
noncomputable section

open SparseUniform O4FirstCap
variable {n m : ℕ} {S c : ℝ}



def remaining (W : Net n m) (i : Fin m) : Submodule ℝ (X n) :=
  Submodule.span ℝ (W.col '' {j | j ≠ i})

theorem fresh_exists {W : Net n m} {i : Fin m} (h : remaining W i ≠ ⊤) :
    ∃ u : X n, perpendicular W i u ∧ u ⬝ᵥ u = 1 := by
  obtain ⟨f,hf,he⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top h.lt_top inferInstance
  obtain ⟨v,rfl⟩ := (dotProductEquiv ℝ (Fin n)).surjective f
  have hv : v ≠ 0 := fun hv' => hf (by rw [hv',map_zero])
  have hd : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
      (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
  let r := Real.sqrt (v ⬝ᵥ v)
  have hr : 0 < r := Real.sqrt_pos.2 hd
  refine ⟨r⁻¹ • v, fun j hj => ?_, ?_⟩
  · have hj' : v ⬝ᵥ W.col j = 0 := by
      change dotProductEquiv ℝ (Fin n) v (W.col j) = 0
      rw [← Submodule.mem_bot ℝ, ←he]
      exact ⟨W.col j, Submodule.subset_span ⟨j,hj,rfl⟩,rfl⟩
    rw [smul_dotProduct,hj',smul_zero]
  · have hr2 : r ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hd.le
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,←hr2]
    field_simp

theorem exact_outside {W : Net n m} {b : X m} {i : Fin m}
    (hS : 0 ≤ S) (hu : S < 1) (hi : row S W b i = 0) :
    W.col i ∉ remaining W i := by
  have h := ((row_zero_iff hS hu W b i).mp hi).2
  have hk : remaining W i ≤ LinearMap.ker (dotProductEquiv ℝ (Fin n) (W.col i)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change (W.transpose * W) i j = 0
    exact (h j).trans (if_neg hj)
  intro hmem
  have h0 : (W.transpose * W) i i = 0 := hk hmem
  rw [h i,if_pos rfl] at h0
  exact one_ne_zero h0

theorem proposition2 {W : Net n m} {b : X m}
    (hm : n < m) (hS : 0 ≤ S) (hu : S < 1) (hc : 0 ≤ c) (h : optimum S c W b) :
    W.rank = n ∧
      ∀ i, row S W b i ≤ variance S ∧
        (W.col i ∉ remaining W i ↔ row S W b i = 0) ∧
        (row S W b i = 0 ↔
          b i = 0 ∧ ∀ j, (W.transpose * W) i j = if j = i then 1 else 0) := by
  have hp (i : Fin m) (hi : remaining W i ≠ ⊤) : row S W b i = 0 := by
    obtain ⟨u,ho,hn⟩ := fresh_exists hi
    exact exact_of_fresh hS hu hc h ho hn
  constructor
  · by_contra hr
    have hne : Submodule.span ℝ (Set.range W.col) ≠ ⊤ := by
      intro he
      apply hr
      rw [Matrix.rank_eq_finrank_span_cols,he]
      simp
    have hall (i : Fin m) : row S W b i = 0 := by
      apply hp
      exact fun hi => hne (top_unique (hi ▸
        (show remaining W i ≤ Submodule.span ℝ (Set.range W.col) from
          Submodule.span_mono (Set.image_subset_range _ _))))
    have hid : W.transpose * W = 1 := by
      ext i j
      rw [((row_zero_iff hS hu W b i).mp (hall i)).2 j, Matrix.one_apply]
      by_cases he : i = j
      · subst j; rfl
      · simp [he,Ne.symm he]
    have hmn := (Matrix.rank_mul_le_right W.transpose W).trans W.rank_le_height
    rw [hid,Matrix.rank_one,Fintype.card_fin] at hmn
    exact (not_le_of_gt hm) hmn
  · intro i
    refine ⟨row_upper hS hu.le hc h i,⟨fun hi => hp i ?_, exact_outside hS hu⟩,
      row_zero_iff hS hu W b i⟩
    intro he
    exact hi (by rw [he]; exact Submodule.mem_top)

#print axioms proposition2

end
end MAIS.O4.Rank
