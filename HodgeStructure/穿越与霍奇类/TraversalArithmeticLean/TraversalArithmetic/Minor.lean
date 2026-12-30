import TraversalArithmetic.Units
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Fintype.Powerset

namespace TraversalArithmetic

open Matrix Finset

variable {R I : Type*}

def leftPick [DecidableEq R] {k : ℕ} (u : Fin k → R) : Matrix (Fin k) R ℤ :=
  Matrix.of fun i j => if u i = j then 1 else 0

def rightPick [DecidableEq I] {k : ℕ} (v : Fin k → I) : Matrix I (Fin k) ℤ :=
  Matrix.of fun i j => if i = v j then 1 else 0

theorem left_pick [Fintype R] [DecidableEq R] {k : ℕ} (u : Fin k → R) (M : Matrix R I ℤ) :
    leftPick u * M = M.submatrix u id := by
  ext i j
  simp [leftPick,Matrix.mul_apply,ite_mul]

theorem right_pick [Fintype I] [DecidableEq I] {k : ℕ} (v : Fin k → I) (M : Matrix R I ℤ) :
    M * rightPick v = M.submatrix id v := by
  ext i j
  simp [rightPick,Matrix.mul_apply,mul_ite]

theorem border {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) (hA : A.det ≠ 0)
    (C : Matrix Unit (Fin k) ℤ) (B : Matrix (Fin k) Unit ℤ) (D : Matrix Unit Unit ℤ)
    (hz : (Matrix.fromBlocks A B C D).det = 0) :
    (C * A.adjugate * B) () () = A.det * D () () := by
  have h := Matrix.det_mul (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℤ) 0
      (-(C * A.adjugate)) (A.det • (1 : Matrix Unit Unit ℤ)))
    (Matrix.fromBlocks A B C D)
  rw [hz,mul_zero,fromBlocks_multiply] at h
  simp only [Matrix.one_mul,Matrix.zero_mul,add_zero,Matrix.neg_mul,
    Matrix.mul_assoc C,Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,neg_add_cancel] at h
  rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_unique (n:=Unit)] at h
  have hz' := (mul_eq_zero.mp h).resolve_left hA
  rw [← Matrix.mul_assoc, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul] at hz'
  exact (neg_add_eq_zero.mp hz')

theorem square_sound {k : ℕ} [Fintype I] (M : Matrix R I ℤ) (u : Fin k → R)
    (v : Fin k → I) (h : (M.submatrix u v).det ≠ 0) : k ≤ Fintype.card I := by
  have he : Function.Injective v := by
    intro i j hij
    by_contra hne
    apply h
    exact Matrix.det_zero_of_column_eq hne (fun z => by simp [hij])
  simpa using Fintype.card_le_of_injective v he

def minorExists (M : Matrix R I ℤ) (k : ℕ) : Prop :=
    ∃ u : Fin k → R, ∃ v : Fin k → I, (M.submatrix u v).det ≠ 0

theorem choose_minor [Fintype I] (M : Matrix R I ℤ) :
    ∃ k ≤ Fintype.card I, minorExists M k ∧ ¬minorExists M (k+1) := by
  classical
  let k := Nat.findGreatest (minorExists M) (Fintype.card I)
  have h0 : minorExists M 0 := by
    exact ⟨Fin.elim0, Fin.elim0, by simp⟩
  have hk : minorExists M k := Nat.findGreatest_spec (Nat.zero_le _) h0
  obtain ⟨u,v,hv⟩ := hk
  refine ⟨k, square_sound M u v hv,⟨u,v,hv⟩,?_⟩
  rintro ⟨u',v',hv'⟩
  have he : k + 1 ≤ k := Nat.le_findGreatest (P:=minorExists M)
    (square_sound M u' v' hv') ⟨u',v',hv'⟩
  omega

theorem vanishes {k : ℕ} (M : Matrix R I ℤ)
    (h : ¬minorExists M (k+1)) (u : Fin k → R) (v : Fin k → I) (i : R) (j : I) :
    (Matrix.fromBlocks (M.submatrix u v) (M.submatrix u (fun _ : Unit => j))
      (M.submatrix (fun _ : Unit => i) v)
      (M.submatrix (fun _ : Unit => i) (fun _ : Unit => j))).det = 0 := by
  let e : Fin k ⊕ Unit ≃ Fin (k+1) := Fintype.equivOfCardEq (by simp)
  rw [← det_reindex_self e]
  by_contra hz
  apply h
  refine ⟨(Sum.elim u (fun _ : Unit => i)) ∘ e.symm,
    (Sum.elim v (fun _ : Unit => j)) ∘ e.symm, ?_⟩
  apply ne_of_eq_of_ne _ hz
  congr 1
  ext a b
  simp only [reindex_apply,submatrix_apply,Function.comp_apply]
  cases e.symm a <;> cases e.symm b <;> rfl

theorem minor_operator [Fintype R] [Fintype I] [DecidableEq R] [DecidableEq I]
    (M : Matrix R I ℤ) {k : ℕ} (u : Fin k → R) (v : Fin k → I)
    (hd : (M.submatrix u v).det ≠ 0) (h : ¬minorExists M (k+1)) :
    ∃ U : Matrix I R ℤ, M * U * M = (M.submatrix u v).det • M := by
  refine ⟨rightPick v * (M.submatrix u v).adjugate * leftPick u, ?_⟩
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (leftPick u),
     left_pick,right_pick]
  ext i j
  have ha := border (M.submatrix u v) hd _ _ _ (vanishes M h u v i j)
  simpa only [Matrix.mul_apply, Matrix.smul_apply,smul_eq_mul,submatrix_apply,id_eq] using ha

end TraversalArithmetic
