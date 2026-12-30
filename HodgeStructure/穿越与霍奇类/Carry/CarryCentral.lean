import CarryPair

namespace Sections
open LinearMap Module Submodule
noncomputable section
variable {K V W H : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup H] [Module K H]
    [FiniteDimensional K V] [FiniteDimensional K W] [FiniteDimensional K H]

structure Data (K B V W H : Type*) [Field K] [AddCommGroup B] [Module K B]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup H] [Module K H] where
  reduce : V →ₗ[K] W
  slots : B →ₗ[K] W
  test : V →ₗ[K] H
  step : V →ₗ[K] V
  move : H →ₗ[K] H
  onto : Function.Surjective reduce
  central : ∀ v, reduce (step v)=0
  commute : ∀ v, move (test v) = test (step v)

variable {B : Type*} [AddCommGroup B] [Module K B] [FiniteDimensional K B]

def good (g : Data K B V W H) := (lifts g.reduce g.test).comap g.slots
def loss (g : Data K B V W H) := finrank K (LinearMap.ker g.move)

omit [FiniteDimensional K B] [FiniteDimensional K V] [FiniteDimensional K W]
  [FiniteDimensional K H] in
theorem good_iff (g : Data K B V W H) (b : B) :
    b ∈ good g ↔ ∃ v, g.test v=0 ∧ g.reduce v=g.slots b := Iff.rfl

theorem one_side (g : Data K B V W H) :
    finrank K B ≤ finrank K (good g) + loss g := by
  have hx := bound g.reduce g.test g.step g.move g.onto g.central g.commute
  have hy := pull_loss g.slots (lifts g.reduce g.test)
  unfold good loss
  omega

variable {V' W' H' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W']
    [Module K W'] [AddCommGroup H'] [Module K H']
    [FiniteDimensional K V'] [FiniteDimensional K W'] [FiniteDimensional K H']

theorem common (a : Data K B V W H) (b : Data K (Dual K B) V' W' H') :
    finrank K B ≤ finrank K (pairImage (good a) (good b)) + loss a + loss b := by
  have hd := one_side b
  rw [Subspace.dual_finrank_eq] at hd
  exact both_losses _ _ (one_side a) hd

end
end Sections
