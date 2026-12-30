module

public import LogRank.RelayCostTable
public import LogRank.RowCodes

/-! Select independent columns and tensor their real left inverse. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.RelayCost

open Finset Matrix
open scoped Classical
variable {X Y : Type} {s : ℕ}

def power (M : Matrix X Y ℝ) (s : ℕ) :
    Matrix (Fin s → X) (Fin s → Y) ℝ :=
  Matrix.of fun x y => ∏ i, M (x i) (y i)

private theorem one_product {I : Type} [DecidableEq I] (u v : Fin s → I) :
    (∏ i, if u i = v i then (1:ℝ) else 0) = if u = v then 1 else 0 := by
  split
  next h => subst v; simp
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem power_floor [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) (s : ℕ) :
    M.rank ^ s ≤ (power M s).rank := by
  obtain ⟨c,hc,_⟩ := code_columns M
  let N := M.submatrix id c
  have hl : LinearIndependent ℝ N.col := hc
  choose w hw using fun i : Fin M.rank =>
    hl.vecMul_surjective (fun j => if i = j then 1 else 0)
  let A : Matrix (Fin s → Fin M.rank) (Fin s → X) ℝ :=
    Matrix.of fun u x => ∏ i, w (u i) (x i)
  let F := (power M s).submatrix id (fun v : Fin s → Fin M.rank => c ∘ v)
  have he : A * F = 1 := by
    ext u v
    rw [Matrix.mul_apply,Matrix.one_apply,← one_product]
    change (∑ x : Fin s → X, (∏ i, w (u i) (x i)) * ∏ i, N (x i) (v i)) = _
    simp only [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i : Fin s => fun x => w (u i) x * N x (v i))]
    exact prod_congr rfl fun i _ => congrFun (hw (u i)) (v i)
  have h := (rank_mul_le_right A F).trans (rank_submatrix_le _ _ _)
  rwa [he,rank_one,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at h

end LogRank.RelayCost
