import KSFullHomotopyBoth

namespace KSHomotopy
open KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R M N : Type} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def once (F : M →ₗ[R] N) : Box M →ₗ[R] Box N where
  toFun x := act F x
  map_add' _ _ := by funext i; simp [act]
  map_smul' _ _ := by funext i; simp [act]

def both (F : M →ₗ[R] N) : Both M →ₗ[R] Both N := once (once F)

theorem onceD (f : R × R) (F : M →ₗ[R] N) (x : Box M) :
    once F (D f x) = D f (once F x) := (commuteD F f x).symm

theorem bothD (f g : R × R) (F : M →ₗ[R] N) (x : Both M) :
    both F (product f g x) = product f g (both F x) := by
  funext i
  change once F (product f g x i) = _
  fin_cases i <;> simp [product,onceD]
  all_goals rfl

theorem onceRound (F : M →ₗ[R] N) (G : N →ₗ[R] M) (e : R)
    (h : ∀ x, G (F x)=e • x) (x : Box M) :
    once G (once F x) = e • x := funext fun _ => h _

theorem bothRound (F : M →ₗ[R] N) (G : N →ₗ[R] M) (e : R)
    (h : ∀ x, G (F x)=e • x) (x : Both M) :
    both G (both F x) = e • x := onceRound _ _ _ (onceRound _ _ _ h) _

def relation (l : M → M) (r : N → N)
    (F : M →ₗ[R] N) (G : N →ₗ[R] M)
    (h : Module.End R M) (k : Module.End R N) :=
  (∀ x, F (l x) = r (F x)) ∧ (∀ y, G (r y) = l (G y)) ∧
  (∀ x, l (h x) + h (l x) = x - G (F x)) ∧
  (∀ y, r (k y) + k (r y) = y - F (G y))

end
end KSHomotopy