import KSFullCellBackward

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

variable {b : Bool}

def difference (x : Arrow (pair U b)) (s : Word) (m : Γ) (z : V) : Box A :=
  fun i => (delta (horizontal i) (x.letter i) s m).val z

theorem coherence (x : Arrow (pair U b)) (s : Word) (m : Γ) (z : V) :
    D (KSSingle.coords b z) (letters x s m z) = parity (difference x s m z) := by
  funext i
  fin_cases i
  · change 0 = (delta (horizontal 0) (x.letter 0) s m).val z
    rw [Arrow.low]
    rfl
  · change _ = -(delta (horizontal 1) (x.letter 1) s m).val z
    rw [Arrow.left]
    change _ = -(-((z (second b)) • (x.letter 0 s m).val z))
    rw [neg_neg]
    rfl
  · change _ = -(delta (horizontal 2) (x.letter 2) s m).val z
    rw [Arrow.right]
    rfl
  change _ = (delta (horizontal 3) (x.letter 3) s m).val z
  rw [Arrow.high]
  change -(z (first b) • (x.letter 1 s m).val z)-z (second b) • (x.letter 2 s m).val z =
    -(z (first b) • (x.letter 1 s m).val z+z (second b) • (x.letter 2 s m).val z)
  abel

def differential (x : Arrow (pair U b)) (s : Word) (m : Γ) (z : V) :=
  parity (difference x s m z)

end
end KSCell