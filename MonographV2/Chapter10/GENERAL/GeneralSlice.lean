import GeneralFlag
namespace MF01.General
open Polynomial
noncomputable section

def phi (N : ℕ→P) (k:ℕ) (W:P) : Fin 3 → ℝ := ![(reduction N k (W^2)).coeff (2^k+2), (reduction N k (W^2)).coeff (2^k+1), (reduction N k (W^2)).coeff 3]

def triTarget (g u v : ℝ) (p : Fin 3→ℝ) : Fin 3→ℝ := ![p 0, p 1 - g*p 0, p 2-u*p 0-v*(p 1-g*p 0)]

def triInverse (g u v : ℝ) (p : Fin 3→ℝ) : Fin 3→ℝ := ![p 0,p 1+g*p 0,p 2+u*p 0+v*p 1]

theorem triTarget_inv (g u v : ℝ) : Function.LeftInverse (triInverse g u v) (triTarget g u v) := by
  intro p; funext i; fin_cases i <;> simp [triInverse,triTarget] ; ring

theorem triTarget_right_inv (g u v : ℝ) : Function.RightInverse (triInverse g u v) (triTarget g u v) := by
  intro p; funext i; fin_cases i <;> simp [triInverse,triTarget] ; ring

/-- The actual map in the §6 3-variable slice, after explicitly invertible triangular output-coordinate operations, has exactly the asserted three quadrics. -/
theorem actual_quadratic_slice (N : ℕ→P) (k:ℕ) (hk:2≤k) (hdegree:∀ j≤k,(N j).natDegree=2^j)
  (hmonic:(N k).Monic) (h1:N 1=X^2) (h2:N 2=X^4) (a b c:ℝ) :
    let d := 2^k
    let M := N (k+1)
    let n := N k
    let l := third N k
    let A := (n^2).coeff (d+2)-M.coeff (d+2)
    let B := (n^2).coeff (d+1)-M.coeff (d+1)-n.coeff (d-1)*A
    let Cc := l (n^2)-l (n*X^2)*A-l (n*X)*B
    triTarget (n.coeff (d-1)) (l (n*X^2)) (l (n*X)) (phi N k (vector n 0 a b c)) =
      ![2*a*b+A*a^2,2*a*c+B*a^2,2*b*c+Cc*a^2] := by
  let d := 2^k
  have hd : 4≤d := Nat.pow_le_pow_right (n:=2) (by decide) hk
  have hZ : (0:P).natDegree≤d/2 := by simp
  obtain ⟨E,F⟩ := high_triangular (N k) (N (k+1)) 0 d hd hmonic (hdegree k le_rfl) hZ a b c
  have H := third_slice (third N k) (third_X2 N k h1) (third_X3 N k) (third_X4 N k hk h2) (N k) a b c
  have r0 : phi N k (vector (N k) 0 a b c) 0 = highCoord d (N (k+1)) (d+2) (vector (N k) 0 a b c ^2) := by
    simp only [phi,Matrix.cons_val_zero]
    exact high_reduction N k hdegree _ (by omega)
  have r1 : phi N k (vector (N k) 0 a b c) 1 = highCoord d (N (k+1)) (d+1) (vector (N k) 0 a b c ^2) := by
    simp only [phi,Matrix.cons_val_one]
    exact high_reduction N k hdegree _ (by omega)
  have r2 : phi N k (vector (N k) 0 a b c) 2 = third N k (vector (N k) 0 a b c ^2) := by
    simp only [phi,Matrix.cons_val_two]
    exact (third_apply N k _).symm
  dsimp [d] at E F r0 r1
  dsimp only
  funext i
  fin_cases i
  · simp [triTarget,r0,E]; ring
  · simp [triTarget,r0,r1,E,F]; ring
  · simp [triTarget,r0,r1,r2,E,F,H]; ring

end
end MF01.General
