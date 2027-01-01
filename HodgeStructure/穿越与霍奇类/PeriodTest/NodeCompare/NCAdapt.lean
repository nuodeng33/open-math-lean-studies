import NCBlock
import Mathlib.Tactic.Abel

namespace NodeCompare

variable {A : Type} [Ring A]

def contracting : Block A := !![0, 0; 1, 0]

theorem contract : D * contracting + contracting * D = (1 : Block A) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, contracting]

theorem straighten (B : Block A) (h : D * B + B * D = 0) :
    D * (B * contracting) + B = (B * contracting) * D := by
  have hh : D * B = -(B * D) := eq_neg_of_add_eq_zero_left h
  have hp : B * D * contracting + B * contracting * D = B := by
    rw [mul_assoc, mul_assoc B contracting, ← mul_add, contract, mul_one]
  rw [← mul_assoc, hh, neg_mul]
  exact neg_add_eq_iff_eq_add.mpr hp.symm

theorem rectified (B N : Block A) (h : D * B + B * D = 0) :
    linProd (D, B+N) (1,B*contracting) =
      linProd (1,B*contracting) (D,N) := by
  simp only [linProd, mul_one, one_mul]
  apply Prod.ext
  · rfl
  · change D * (B * contracting) + (B + N) = N + (B * contracting) * D
    rw [← add_assoc, straighten B h, add_comm]

theorem upper_form (N : Block A) (h : D*N = N*D) : N = upper (N 0 0) (N 0 1) := by
  have h₁ := congrArg (fun M : Block A => M 0 0) h
  have h₂ := congrArg (fun M : Block A => M 0 1) h
  simp [D, Matrix.mul_apply, Fin.sum_univ_two] at h₁ h₂
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, h₁, h₂]

theorem relations (B N : Block A)
    (torsion : ∀ x : Block A, x + x = 0 → x = 0)
    (h₁ : linProd (D,B+N) (D,B-N) = (0,0))
    (h₂ : linProd (D,B-N) (D,B+N) = (0,0)) :
    D * B + B * D = 0 ∧ D * N = N * D := by
  have e₁ := congrArg Prod.snd h₁
  have e₂ := congrArg Prod.snd h₂
  simp only [linProd, add_mul, mul_sub, sub_mul, mul_add] at e₁ e₂
  constructor
  · apply torsion
    calc
      _ = (D * B - D * N + (B * D + N * D)) +
        (D * B + D * N + (B * D - N * D)) := by abel
      _ = 0 := by rw [e₁, e₂, add_zero]
  · apply sub_eq_zero.mp
    apply torsion
    calc
      _ = (D * B + D * N + (B * D - N * D)) -
        (D * B - D * N + (B * D + N * D)) := by abel
      _ = 0 := by rw [e₁, e₂, sub_self]

theorem comparison (B N : Block A) (F J : A) (k : ℕ)
    (torsion : ∀ x : Block A, x + x = 0 → x = 0)
    (h₁ : linProd (D,B+N) (D,B-N) = (0,0))
    (h₂ : linProd (D,B-N) (D,B+N) = (0,0)) :
    ∃ C : Block A, linProd (1,C) (1,-C) = (1,0) ∧
      linProd (D,B+N) (1,C) = linProd (1,C) (D,N) ∧
      linProd (D,B-N) (1,C) = linProd (1,C) (D,-N) ∧
      N = upper (N 0 0) (N 0 1) ∧ reesData (N 0 0) (N 0 1) F J k := by
  obtain ⟨hb, hn⟩ := relations B N torsion h₁ h₂
  refine ⟨B*contracting, (inverse _).1, rectified B N hb, ?_, upper_form N hn, rees _ _ F J k⟩
  rw [sub_eq_add_neg]
  exact rectified B (-N) hb

end NodeCompare
