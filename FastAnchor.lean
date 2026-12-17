module

public import ExactAnchor

@[expose] public section

/-! The independent determinant checker can use exact Hessenberg sparsity
without assuming any numerical value of a pivot. Only the first new column
is modified by an elimination step. -/
open Matrix
open scoped BigOperators

namespace IE28

variable {K : Type*} [Field K]

def isLowerHessenberg {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ i j, i.val+1 < j.val → A i j = 0

def hessColumn {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) K) :
    Matrix (Fin n) (Fin n) K :=
  fun i j => if j.val = 0 then A i.succ j.succ - (A i.succ 0 / A 0 0) * A 0 j.succ else A i.succ j.succ

theorem hessColumn_eq {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (h : isLowerHessenberg A) : hessColumn A = eliminateColumn A := by
  ext i j : 1
  unfold hessColumn eliminateColumn
  by_cases hj : j.val = 0
  · simp [hj]
  · have hh : (0 : Fin (n+1)).val+1 < j.succ.val := by
      simp only [Fin.val_zero,Fin.val_succ]
      omega
    rw [if_neg hj,h _ _ hh,mul_zero,sub_zero]

theorem hessColumn_lowerHessenberg {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (h : isLowerHessenberg A) : isLowerHessenberg (hessColumn A) := by
  intro i j hij
  have hn : j.val ≠ 0 := by omega
  rw [hessColumn,if_neg hn]
  exact h _ _ (by simp only [Fin.val_succ]; omega)

def exactHessDet [DecidableEq K] : (n : ℕ) → Matrix (Fin n) (Fin n) K → Option K
  | 0, _ => some 1
  | n+1, A => if A 0 0 = 0 then none else
      (exactHessDet n (hessColumn A)).map (fun a => A 0 0*a)

theorem exactHessDet_eq [DecidableEq K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (h : isLowerHessenberg A) : exactHessDet n A = exactDet n A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [exactHessDet,exactDet,ih _ (hessColumn_lowerHessenberg A h),hessColumn_eq A h]

def checkHessAnchor {n : ℕ} (p : Fin (n+1) → ℚ) (t R : ℚ) : Prop :=
  ∀ i : Fin (n+3),
    exactHessDet (n+2) (1 + anchorX i.val • exactConfluent p t) =
      some (1 + R * (anchorX i.val)^(n+1))

theorem exactConfluent_hessenberg_rat {n : ℕ} (p : Fin (n+1) → ℚ) (t : ℚ) :
    isLowerHessenberg (exactConfluent p t) := by
  intro i j hij
  have hP := exactConfluent_map (Rat.castHom ℝ) p t
  rw [exactConfluent_physical] at hP
  have h := congrFun (congrFun hP i) j
  change ((exactConfluent p t i j : ℚ) : ℝ) = _ at h
  rw [confluentOrdered_hessenberg _ _ i j (by exact_mod_cast hij)] at h
  exact_mod_cast h

theorem checkHessAnchor_sound {n : ℕ} (p : Fin (n+1) → ℚ) (t R : ℚ)
    (h : checkHessAnchor p t R) : checkAnchor p t R := by
  intro i
  rw [← exactHessDet_eq]
  · exact h i
  · intro k l hkl
    have hne : k ≠ l := by intro H; subst l; omega
    simp [hne,exactConfluent_hessenberg_rat p t k l hkl]

#print axioms IE28.checkHessAnchor_sound

end IE28
