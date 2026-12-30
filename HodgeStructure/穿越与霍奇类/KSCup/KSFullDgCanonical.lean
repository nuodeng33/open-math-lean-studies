import KSFullDgScale

namespace KSDg
open KSKoszul KSUnary
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R A B C E : Type} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup E] [Module R E]

open KSOperator

def first (b : Bool) (x : Box A) : Both R →ₗ[R] Box A := if b then remain x else remove x

def last (b : Bool) (x : Box (B →ₗ[R] R)) : Box B →ₗ[R] Both R :=
  if b then adjoin x else addBack x

theorem beginning (b : Bool) (x : Word → Box A) (y : Word → Box (A →ₗ[R] B)) (n : ℕ) (s : Word) :
    full (first (R:=R) b) fromOne x y n s =
      beginMap b (x s) (fun p => profile n p (y (advance p s))) := by
  rw [expanded _ _ fromZero fromZ]
  cases b <;> rfl

theorem crossing (x : Word → Box (A →ₗ[R] B)) (y : Word → Box (B →ₗ[R] C)) (n : ℕ) (s : Word) :
    full fromOne intoOne x y n s =
      middle (x s) (fun p => profile n p (y (advance p s))) := by
  exact expanded _ _ intoZero intoZ _ _ _ _

theorem ending (b : Bool) (x : Word → Box (A →ₗ[R] B)) (y : Word → Box (B →ₗ[R] R))
    (n : ℕ) (s : Word) :
    full intoOne (last b) x y n s =
      endMap b (x s) (fun p => profile n p (y (advance p s))) := by
  have t : last b (0:Box (B →ₗ[R] R)) = 0 := by
    cases b
    · simp only [last,Bool.false_eq_true,ite_false,backZero]
    simp only [last,ite_true,adjoinZero]
  have u (k : ℤ) (v : Box (B →ₗ[R] R)) : last b (k • v) = k • last b v := by
    unfold last
    split
    · exact adjoinZ _ _
    exact backZ _ _
  rw [expanded _ _ t u]
  cases b <;> rfl

end
end KSDg