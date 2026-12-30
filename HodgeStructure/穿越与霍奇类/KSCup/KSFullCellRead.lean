import KSFullOperatorOrient

namespace KSCell
open KSOperator KSUnary KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ Data V Sec)
open KSPlane (grid Cell)
variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
variable {B : Type} [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
variable {C : Type} [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
variable {U : Data A} {W : Data B} {Z : Data C}

def take (t : (grid A).Total) {n : ℕ} (w : Cell n) (m : Γ) (z : V) : Both A :=
  fun i j => (t n (m,w) i j).val z

def letters {b : Bool} (x : Arrow (pair U b)) (s : Word) (m : Γ) (z : V) : Box A :=
  fun i => (x.letter i s m).val z

def before {b : Bool} (x : Arrow (pair U b)) {n : ℕ} (w : Cell n) (m : Γ) (z : V) : Box A :=
  letters x (word w) m z

def after {b : Bool} (x : Arrow (pair U b)) {n : ℕ} (w : Cell n) (m : Γ) (z : V)
    (p : ℕ) : Box A := letters x (advance p (word w)) m z

def suffix {b : Bool} (x : Arrow (pair U b)) {n : ℕ} (w : Cell n) (m : Γ) (z : V)
    (p : ℕ) : Box A := profile n p (after x w m z p)

def asFunction (P : ProductRule U W Z) := fun a b => P.value a b

omit [FiniteDimensional ℂ A] in
theorem twistEval (i j : Fin 4) (v : Coef A) (m : Γ) (z : V) :
    (twist i j v m).val z = twist i j ((v m).val z) := by
  unfold twist
  split <;> rfl

omit [FiniteDimensional ℂ A] in
theorem maskEval (i j : Fin 4) (n : ℕ) (v : Both (Sec A)) (z : V) :
    (mask n v i j).val z = mask n (fun a b => (v a b).val z) i j := by
  unfold mask
  split <;> rfl

end
end KSCell