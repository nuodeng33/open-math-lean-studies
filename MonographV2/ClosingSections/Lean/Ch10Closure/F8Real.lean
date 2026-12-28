import Ch10Closure.F8Integral
import Ch10Closure.F8ActualModel

/-! Real nonvanishing for the four remainder minors (F8). These are the
low coefficients of polynomial remainders in the stated column order. -/
namespace Ch10Closure.F8Transfer
open Polynomial Ch10Closure.IsolatedGapModel Ch10Closure.PromotionFullRank
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 12000

theorem reduced_matrix {k : ℕ} (N : ℕ) (ik a : F8Ring) (hk : (k:F8Ring)*ik = 1) :
    actualF8Matrix N k ik a = matrix N k a := by
  have hh : actualF8H k ik a = H k a := H_spec ik a hk
  have ht : actualF8T k ik a = T k a :=
    congrArg (fun p => p * LPoly k a 1) hh
  have hd : actualF8D k ik a = D k a := D_spec ik a hk
  have hc : actualF8Cols k ik a = columns k a := by
    simp only [actualF8Cols,hh,ht]
    rfl
  rw [actualF8Matrix,hc,hd]
  rfl

def realMatrix (N k : ℕ) (a : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  let ik := (k:ℝ)⁻¹
  let A := HPoly k ik a 1 (g k a)
  let B := TPoly k ik a 1 (g k a)
  let V := DPoly k ik a 1 (g k a) ![1,1,2,1,1]
  let Y := Q k a
  let C := [1,X,X^2,X^4,A,B*A] ++ (if k == 4 then [B*B] else []) ++
    [Y,Y*X,Y*X^2,Y*X^4,Y*A]
  Matrix.of fun i j => (((C.getD j.val 0) %ₘ V).coeff i.val)

theorem real_eq {k : ℕ} (N : ℕ) (a : ℝ) (hk : 0 < k) :
    realMatrix N k a = matrix N k a := by
  have him := mul_inv_cancel₀ (show (k:ℝ) ≠ 0 by positivity)
  simp only [realMatrix,D_spec _ _ him,TPoly,H_spec _ _ him]
  rfl

theorem real_det_ne_zero {N k : ℕ} (hk : 0 < k) (ik : F8Ring) (hki : (k:F8Ring)*ik = 1)
    (a : ℤ) {r : F8Ring} (hr : r ≠ 0) (he : (actualF8Matrix N k ik a).det = r) :
    (realMatrix N k a).det ≠ 0 := by
  rw [real_eq N _ hk]
  apply transfer a
  rw [←reduced_matrix N ik _ hki,he]
  exact hr

theorem real_f8_3_1 : (realMatrix 11 3 1).det ≠ 0 := by
  have x := real_det_ne_zero (N:=11) (k:=3) (by decide) 673 (by decide +kernel) 1
    (r:=532) (by decide +kernel) (by simpa using f8_actual3_a1)
  simpa using x
#print axioms real_f8_3_1

theorem real_f8_3_2 : (realMatrix 11 3 2).det ≠ 0 := by
  have x := real_det_ne_zero (N:=11) (k:=3) (by decide) 673 (by decide +kernel) 2
    (r:=20) (by decide +kernel) (by simpa using f8_actual3_a2)
  simpa using x
#print axioms real_f8_3_2

theorem real_f8_4_1 : (realMatrix 12 4 1).det ≠ 0 := by
  have x := real_det_ne_zero (N:=12) (k:=4) (by decide) 757 (by decide +kernel) 1
    (r:=267) (by decide +kernel) (by simpa using f8_actual4_a1)
  simpa using x
#print axioms real_f8_4_1

theorem real_f8_4_2 : (realMatrix 12 4 2).det ≠ 0 := by
  have x := real_det_ne_zero (N:=12) (k:=4) (by decide) 757 (by decide +kernel) 2
    (r:=654) (by decide +kernel) (by simpa using f8_actual4_a2)
  simpa using x
#print axioms real_f8_4_2
end
end Ch10Closure.F8Transfer
