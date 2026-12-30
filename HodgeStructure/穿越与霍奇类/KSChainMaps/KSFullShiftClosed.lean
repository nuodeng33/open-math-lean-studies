import KSFullShiftPairs

namespace KSShift
open KSUnary KSBar KSModel KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDg (neg)
variable {X Y Z : Type}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

open KSOperator (sheet)

theorem oneZero : (one X 0).d = 0 := by
  apply AddMonoidHom.ext
  intro x
  change D (0:ℂ × ℂ) x = 0
  funext i
  fin_cases i <;> simp [D]

theorem twoZero : (two X 0 0).d = 0 := by
  apply AddMonoidHom.ext
  intro x
  change product (0:ℂ × ℂ) (0:ℂ × ℂ) x = 0
  funext i j
  fin_cases i <;> fin_cases j <;> simp [product,D]

omit [Module ℂ X] [Module ℂ Y] in
theorem mapDelta (F : X →+ Y) (n : ℕ) (a : Word → X) (w : Word) :
    F (delta n a w) = delta n (fun s => F (a s)) w := by
  simp only [delta,map_sum,map_zsmul]

omit [Module ℂ X] in
theorem component (n : ℕ) (a : Word → Box X) (w : Word) (i : Fin 4) :
    delta n a w i = delta n (fun s => a s i) w := by
  let u : Box X →+ X := ⟨⟨fun t => t i,rfl⟩,fun _ _ => rfl⟩
  exact mapDelta u _ _ _

omit [Module ℂ X] in
theorem projection (p : ℕ) (a : Word → Box X) (w : Word) :
    delta p (fun s => sheet p (a s)) w =
      sheet p (fun i => delta (horizontal i) (fun s => a s i) w) := by
  funext i
  rw [component]
  by_cases h : p = horizontal i
  · simp only [sheet,h,ite_true]
  simp [sheet,h,delta]

theorem adjacent (p : ℕ) (f : ℂ × ℂ) (x : Box X) :
    D f (sheet (p+1) x) = sheet p (D f x) := by
  funext i
  fin_cases i <;> simp [D,sheet,horizontal] <;> split_ifs <;> simp_all

omit [Module ℂ X] in
theorem preserveParity (p : ℕ) (x : Box X) :
    parity (sheet p x) = sheet p (parity x) := by
  funext i
  fin_cases i <;> simp [sheet,parity] <;> split <;> simp

end
end KSShift