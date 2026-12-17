module

public import TaylorRays
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

/-! A certified rational determinant evaluator. It has a computable
nonzero-pivot check; a failed guard is not interpreted as zero. -/
open Matrix
open scoped BigOperators

namespace IE28

variable {K : Type*} [Field K]

def eliminateColumn {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) K) :
    Matrix (Fin n) (Fin n) K :=
  fun i j => A i.succ j.succ - (A i.succ 0 / A 0 0) * A 0 j.succ

theorem determinant_leading_elimination {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (hA : A 0 0 ≠ 0) :
    A.det = A 0 0 * (eliminateColumn A).det := by
  let E : Matrix (Fin (n+1)) (Fin (n+1)) K :=
    Matrix.of fun i j => (if i = j then 1 else 0) -
      if i ≠ 0 ∧ j = 0 then A i 0 / A 0 0 else 0
  have hE : E.det = 1 := by
    rw [Matrix.det_of_lowerTriangular E]
    · apply Finset.prod_eq_one
      intro i _
      have h : ¬(i ≠ 0 ∧ i = 0) := fun hi => hi.1 hi.2
      simp [E,h]
    · intro i j hij
      have hh : i < j := hij
      have h0 : j ≠ 0 := (Fin.zero_le i).trans_lt hh |>.ne'
      simp [E,ne_of_lt hh,h0]
  have eval (i j : Fin (n+1)) :
      (E*A) i j = A i j - ((if i = 0 then 0 else A i 0/A 0 0):K)*A 0 j := by
    rw [Matrix.mul_apply]
    simp only [E,Matrix.of_apply,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Fin.sum_univ_succ]
    have hS : ∑ x : Fin n, (if i ≠ 0 ∧ x.succ = 0 then A i 0 / A 0 0 * A x.succ j else 0) = 0 := by
      simp
    rw [hS,add_zero]
    by_cases hi : i = 0 <;> simp [hi]
  have hstep : (E*A).det = A 0 0 * (eliminateColumn A).det := by
    rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
    have hS : ∑ i : Fin n, (-1 : K) ^ (i.succ : ℕ) * (E * A) i.succ 0 *
        (submatrix (E * A) i.succ.succAbove Fin.succ).det = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hZ : (E*A) i.succ 0 = 0 := by
        rw [eval,if_neg (Fin.succ_ne_zero _),div_mul_cancel₀ _ hA,sub_self]
      rw [hZ,mul_zero,zero_mul]
    rw [hS,add_zero,eval,if_pos rfl,zero_mul,sub_zero]
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero]
    have H : (E*A).submatrix Fin.succ Fin.succ = eliminateColumn A := by
      ext i j
      simp [Matrix.submatrix_apply,eval,eliminateColumn]
    rw [H]
  rwa [Matrix.det_mul,hE,one_mul] at hstep

def exactDet [DecidableEq K] : (n : ℕ) → Matrix (Fin n) (Fin n) K → Option K
  | 0, _ => some 1
  | n+1, A => if A 0 0 = 0 then none else
      (exactDet n (eliminateColumn A)).map (fun a => A 0 0*a)

theorem exactDet_sound [DecidableEq K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (d : K) (h : exactDet n A = some d) : A.det = d := by
  induction n generalizing d with
  | zero =>
    rw [exactDet,Option.some.injEq] at h
    rw [Matrix.det_fin_zero,h]
  | succ n ih =>
    by_cases h₀ : A 0 0 = 0
    · simp [exactDet,h₀] at h
    · rw [determinant_leading_elimination A h₀]
      rw [exactDet,if_neg h₀] at h
      cases he : exactDet n (eliminateColumn A) with
      | none => simp [he] at h
      | some y =>
        simp only [he,Option.map_some,Option.some.injEq] at h
        rw [ih _ _ he,h]

#print axioms IE28.exactDet_sound

end IE28
