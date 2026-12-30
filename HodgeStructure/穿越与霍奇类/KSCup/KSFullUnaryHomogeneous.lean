import KSFullUnarySolve

namespace KSUnary
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M : Type} [AddCommGroup M]

namespace Action
variable (U : Action M)

def high (x : M) (s : Word) := U.move (s 0) x
def middle (f : Δ → M) (s : Word) := U.move (s 0) (f (s 1-s 0))
def low (f : Δ → Δ → M) (s : Word) :=
  U.move (s 0) (f (s 1-s 0) (s 2-s 1))

theorem highEq (x : M) : U.equivariant (U.high x) := by
  intro a s
  rw [high,high,addAll,U.translate]

theorem midEq (x : Δ → M) : U.equivariant (U.middle x) := by
  intro a s
  simp only [middle,addAll,add_sub_add_right_eq_sub,U.translate]

theorem lowEq (x : Δ → Δ → M) : U.equivariant (U.low x) := by
  intro a s
  simp only [low,addAll,add_sub_add_right_eq_sub,U.translate]

theorem highD (x : M) (s : Word) :
    delta 0 (U.high x) s = -U.move (s 0) (x-U.move (s 1-s 0) x) := by
  rw [deltaZero,map_sub,U.together,show s 0+(s 1-s 0)=s 1 by abel,neg_sub]
  rfl

theorem midD (f : Δ → M) (s : Word) :
    delta 1 (U.middle f) s = U.move (s 0) (U.one f (s 1-s 0) (s 2-s 1)) := by
  rw [deltaOne,one,map_add,map_sub,U.together,show s 0+(s 1-s 0)=s 1 by abel,
    show s 1-s 0+(s 2-s 1) = s 2-s 0 by abel]
  rfl

theorem lowD (f : Δ → Δ → M) (s : Word) :
    delta 2 (U.low f) s =
      U.move (s 0) (U.two f (s 1-s 0) (s 2-s 1) (s 3-s 2)) := by
  rw [deltaTwo,two,map_sub,map_add,map_sub,U.together,show s 0+(s 1-s 0)=s 1 by abel,
    show s 1-s 0+(s 2-s 1) = s 2-s 0 by abel,
    show s 2-s 1+(s 3-s 2) = s 3-s 1 by abel]
  rfl

end Action

end
end KSUnary