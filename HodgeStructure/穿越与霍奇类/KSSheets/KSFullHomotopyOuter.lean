import KSFullHomotopyOne

namespace KSHomotopy
open KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R M N : Type} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem prodNeg (f g : R × R) (x : Both M) :
    product f g (-x) = -product f g x := by
  funext i
  fin_cases i <;> simp [product,Dneg] <;> abel

def keep (g : R × R) (x : Both M) : Both M :=
  ![-D g (x 0),D g (x 1),D g (x 2),-D g (x 3)]

theorem identity (f g : R × R) (x : Both M) :
    product f g x = -D f x + keep g x := by
  funext i
  fin_cases i <;> simp [product,D,keep]
  abel_nf
  simp

theorem anticommutes (a b : R) (g : R × R) (x : Both M) :
    keep g (lower a b x) + lower a b (keep g x) = 0 := by
  funext i
  fin_cases i <;> simp [keep,lower,Dzero,Dneg,scaleD,minusD]

theorem outer (a b : R) (f g : R × R) (x : Both M) :
    product f g (-lower a b x) - lower a b (product f g x) =
      (f.1*a + f.2*b) • x := by
  rw [←contraction,prodNeg,identity,identity,map_add,map_neg,
    eq_neg_of_add_eq_zero_left (anticommutes a b g x)]
  abel

def transpose (R : Type) [CommRing R] [Module R M] : Both M →ₗ[R] Both M :=
  KSOperator.swapped

theorem swapped (x : Both M) : transpose R (transpose R x) = x := KSOperator.twice _

theorem swapD (f g : R × R) (x : Both M) :
    transpose R (product f g x) = product g f (transpose R x) := KSOperator.swapD _ _ _

def inner (c d : R) : Both M →ₗ[R] Both M :=
  (transpose R).comp ((-lower c d).comp (transpose R))

theorem second (c d : R) (f g : R × R) (x : Both M) :
    product f g (inner c d x) + inner c d (product f g x) =
      (g.1*c + g.2*d) • x := by
  have a := congrArg (transpose R) (outer c d g f (transpose R x))
  rw [map_sub,swapD,map_smul,swapped] at a
  rw [sub_eq_add_neg,←map_neg (transpose R),←swapD f g] at a
  exact a

end
end KSHomotopy