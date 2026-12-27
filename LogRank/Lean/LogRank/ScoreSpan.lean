module

public import LogRank.RealMenuDet
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
A largest minor chooses as many rows as the rank. Their pointwise
sum of absolute values dominates every row. The linear combination
coefficients are simultaneously bounded by one.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Scores

open Matrix Finset
variable {X Y : Type} {r : ℕ}

theorem cramer_sum (A : Matrix (Fin r) (Fin r) ℝ) (z : Fin r → ℝ)
    (L : (Fin r → ℝ) →ₗ[ℝ] ℝ) :
    A.det * L z = ∑ i, (A.updateRow i z).det * L (A i) := by
  have h := mulVec_cramer Aᵀ z
  rw [mulVec_transpose,vecMul_eq_sum,det_transpose] at h
  simpa only [map_sum,map_smul,cramer_transpose_apply,smul_eq_mul] using
    (congrArg L h).symm

variable [Fintype X] [Fintype Y]

omit [Fintype X] [Fintype Y] in
theorem column_read (M : Matrix X Y ℝ) (c : Fin r → Y)
    (he : Submodule.span ℝ (Set.range (M.col ∘ c)) =
      Submodule.span ℝ (Set.range M.col)) (y : Y) :
    ∃ L : (Fin r → ℝ) →ₗ[ℝ] ℝ, ∀ x, L (fun j => M x (c j)) = M x y := by
  have hy : M.col y ∈ Submodule.span ℝ (Set.range (M.col ∘ c)) := by
    rw [he]
    exact Submodule.subset_span (Set.mem_range_self y)
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
  let L := ∑ i, a i • (LinearMap.proj i : (Fin r → ℝ) →ₗ[ℝ] ℝ)
  refine ⟨L,fun x => ?_⟩
  simpa only [L,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    Finset.sum_apply,Pi.smul_apply,Function.comp_apply,Matrix.col_apply] using congrFun ha x

theorem largest (M : Matrix X Y ℝ) :
    ∃ (c : Fin M.rank → Y) (s : Fin M.rank → X),
      Submodule.span ℝ (Set.range (M.col ∘ c)) =
        Submodule.span ℝ (Set.range M.col) ∧
      0 < |(M.submatrix s c).det| ∧ ∀ v, |(M.submatrix v c).det| ≤ |(M.submatrix s c).det| := by
  obtain ⟨c,hc,he⟩ := code_columns M
  obtain ⟨v,hv⟩ := RealMenu.coordinates _ hc
  have hn : (M.submatrix v c).det ≠ 0 := by
    rw [← det_transpose]
    exact hv
  obtain ⟨s,_,hs⟩ := univ.exists_max_image (fun s => |(M.submatrix s c).det|)
    ⟨(v : Fin M.rank → X),mem_univ _⟩
  exact ⟨c,s,he,(abs_pos.mpr hn).trans_le (hs v (mem_univ _)),fun t => hs t (mem_univ _)⟩

theorem spanner (M : Matrix X Y ℝ) :
    ∃ s : Fin M.rank → X, ∀ x y, |M x y| ≤ ∑ i, |M (s i) y| := by
  obtain ⟨c,s,he,hp,hm⟩ := largest M
  refine ⟨s,fun x y => ?_⟩
  let A := M.submatrix s c
  let z (j : Fin M.rank) := M x (c j)
  obtain ⟨L,hL⟩ := column_read M c he y
  have h1 : L z = M x y := hL x
  have h2 (i : Fin M.rank) : L (A i) = M (s i) y := hL _
  have ht : A.det * M x y = ∑ i, (A.updateRow i z).det * M (s i) y := by
    simpa only [h1,h2] using cramer_sum A z L
  apply le_of_mul_le_mul_left _ hp
  change |A.det| * |M x y| ≤ |A.det| * _
  rw [← abs_mul,ht,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]
  have eq : A.updateRow i z = M.submatrix (Function.update s i x) c := by
    ext j l
    by_cases hj : j = i <;> simp [A,z,Matrix.updateRow_apply,hj]
  rw [eq]
  exact mul_le_mul_of_nonneg_right (hm _) (abs_nonneg _)

/-- Bound even a target-dependent choice of row by the rank times
the largest absolute row sum. -/
theorem adaptive_sum (M : Matrix X Y ℝ) (u : Y → X) {B : ℝ}
    (h : ∀ x, ∑ y, |M x y| ≤ B) :
    ∑ y, |M (u y) y| ≤ M.rank * B := by
  obtain ⟨s,hs⟩ := spanner M
  apply le_trans (sum_le_sum (s := univ) (fun y _ => hs (u y) y))
  rw [sum_comm]
  apply le_trans (sum_le_sum fun i _ => h (s i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- A subset of targets passes if some row attains the threshold
at each of its points. The winning rows can differ at every point. -/
theorem covered_sum (M : Matrix X Y ℝ) (S : Finset Y) {v B : ℝ}
    (hc : ∀ y ∈ S, ∃ x, v ≤ |M x y|) (h : ∀ x, ∑ y, |M x y| ≤ B) :
    S.card * v ≤ M.rank * B := by
  obtain ⟨s,hs⟩ := spanner M
  rw [← nsmul_eq_mul,← sum_const]
  calc
    _ ≤ ∑ y ∈ S, ∑ i, |M (s i) y| := by
      refine sum_le_sum fun y hy => ?_
      obtain ⟨x,hx⟩ := hc y hy
      exact hx.trans (hs x y)
    _ = ∑ i, ∑ y ∈ S, |M (s i) y| := sum_comm
    _ ≤ ∑ _ : Fin M.rank, B :=
      sum_le_sum fun i _ => (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => abs_nonneg _)).trans (h _)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end LogRank.Scores
