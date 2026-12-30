import KSFullUnaryProduct

namespace KSUnary
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)

structure Action (M : Type) [AddCommGroup M] where
  move : Δ → M →+ M
  identity : ∀ x, move 0 x = x
  together : ∀ a b x, move a (move b x) = move (a+b) x

variable {M : Type} [AddCommGroup M]
namespace Action
variable (U : Action M)

def equivariant (F : Word → M) := ∀ (a : Δ) (s : Word), F (addAll a s) = U.move a (F s)

theorem translate (a b : Δ) (x : M) : U.move b (U.move a x) = U.move (a+b) x := by
  rw [U.together,add_comm b a]

def one (b : Δ → M) (a c : Δ) := U.move a (b c)-b (a+c)+b a

def two (b : Δ → Δ → M) (a c d : Δ) := U.move a (b c d)-b (a+c) d+b a (c+d)-b a c

theorem boundary (b : Δ → M) (a c d : Δ) : U.two (U.one b) a c d = 0 := by
  simp only [one,two,map_add,map_sub,U.together,add_assoc]
  abel

theorem cancels (x : M) (a c : Δ) : U.one (fun t => x-U.move t x) a c = 0 := by
  rw [one,map_sub,U.together]
  abel

end Action

structure Pair (M : Type) [AddCommGroup M] extends Action M where
  l : M →+ M
  r : M →+ M
  left : ∀ a x, move a (l x) = l (move a x)
  right : ∀ a x, move a (r x) = r (move a x)
  regular : ∀ x y, l x + r y = 0 → ∃ z, -r z = x ∧ l z = y
  mono : ∀ z, l z = 0 → z=0

structure Arrow (E : Pair M) where
  a : M
  b : Δ → M
  c : Δ → M
  d : Δ → Δ → M
  one : ∀ u, E.l (b u) + E.r (c u) = a-E.move u a
  two : ∀ u v, -E.r (d u v) = E.toAction.one b u v
  three : ∀ u v, E.l (d u v) = E.toAction.one c u v
  four : ∀ u v w, E.toAction.two d u v w = 0

end
end KSUnary