import KSFullCellAll

namespace KSDg
open KSKoszul KSUnary
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R A B C E : Type} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup E] [Module R E]

def neg (u : ℕ) : ℤ := (-1:ℤ)^u

theorem sum (a b : ℕ) : neg (a+b) = neg a * neg b := pow_add _ _ _
theorem square (a : ℕ) : neg a * neg a = 1 := by
  rw [neg,←mul_pow]
  simp

theorem next (a : ℕ) : neg (a+1) = -neg a := by rw [sum]; simp [neg]

theorem splitLeft (u p q : ℕ) :
    neg ((u+p+1)*q) = neg ((u+p)*q) * neg q := by rw [add_mul,one_mul,sum]

theorem sign (i j : Fin 4) :
    neg ((wt i + 1 + horizontal i)*horizontal j) =
      if horizontal j % 2 = 0 then 1 else -1 := by
  fin_cases i <;> fin_cases j <;> decide

theorem applied (x : Box A) (i j : Fin 4) :
    neg ((wt i + 1 + horizontal i)*horizontal j) • x j = parity x j := by
  rw [sign,KSOperator.parityAt]
  split <;> simp

def compose : (A →ₗ[R] B) →+ (B →ₗ[R] C) →+ (A →ₗ[R] C) where
  toFun F := {
    toFun G := G.comp F
    map_zero' := by ext; simp
    map_add' _ _ := by ext; simp }
  map_zero' := by
    apply AddMonoidHom.ext
    intro G
    exact LinearMap.ext fun _ => map_zero G
  map_add' F G := by
    apply AddMonoidHom.ext
    intro H
    exact LinearMap.ext fun _ => map_add H _ _

def graded (u p q : ℕ) (F : Word → (A →ₗ[R] B)) (G : Word → (B →ₗ[R] C)) (s : Word) :=
    neg ((u+p)*q) • cup compose p F G s

theorem terms (u p q : ℕ) (F : Word → (A →ₗ[R] B)) (G : Word → (B →ₗ[R] C)) (s : Word) :
    graded u p q F G s = neg ((u+p)*q) • (G (advance p s)).comp (F s) := rfl

end
end KSDg