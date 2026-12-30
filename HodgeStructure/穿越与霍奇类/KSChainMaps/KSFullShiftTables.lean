import KSFullShiftClosed

namespace KSShift
open KSUnary KSBar KSModel KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDg (neg)
variable {X Y Z : Type}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

open KSOperator (sheet)
variable (f : ℂ × ℂ) (x : Word → Box X)

def columns (p : ℕ) (w : Word) := sheet p (x w)
def source :=
  (∀ i, order (horizontal i) (fun w => x w i)) ∧
  ∀ w, D f (x w) = parity (fun i => delta (horizontal i) (fun s => x s i) w)

omit [Module ℂ X] in
theorem outside (p : ℕ) (h : 3 ≤ p) : columns x p=0 := by
  funext w i
  have a := KSUnary.sumTwo i
  exact ite_eq_right (show p ≠ horizontal i by omega)

theorem pure (h : source f x) : KSModel.respects (one X f) 1 (columns x) := by
  constructor
  · intro p s t k
    funext i
    by_cases e : p=horizontal i
    · subst p
      simp only [columns,sheet,ite_true,h.1 i s t k]
    simp [columns,sheet,e]
  intro p w
  change -parity (sheet p (x w)) = neg (1+p) • sheet p (x w)
  rw [add_comm 1,KSDg.next,neg_smul]
  apply congrArg Neg.neg
  funext i
  rw [KSOperator.parityAt,Pi.smul_apply]
  by_cases e : p = horizontal i
  · subst p
    fin_cases i <;> simp [horizontal,neg]
  simp [sheet,e]

theorem closed (h : source f x) : KSModel.boundary (one X f) (columns x)=0 := by
  funext p w
  cases p with
  | zero =>
    change D f (sheet 0 (x w)) = 0
    funext i
    fin_cases i <;> simp [D,sheet,horizontal]
  | succ p =>
    change D f (sheet (p+1) (x w)) + -parity (delta p (fun s => sheet p (x s)) w)=0
    rw [adjacent,projection,h.2,preserveParity,add_neg_cancel]

end
end KSShift