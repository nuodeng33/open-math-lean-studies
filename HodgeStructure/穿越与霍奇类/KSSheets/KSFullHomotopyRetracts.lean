import KSFullHomotopyNatural

namespace KSHomotopy
open KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R M N : Type} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

variable (F : M →ₗ[R] N) (G : N →ₗ[R] M) (e : R)
    (h : ∀ x, G (F x)=e • x) (k : ∀ y, F (G y)=e • y)

include h k in
theorem oneRetract (f : R × R) (a b : R) (p : f.1*a + f.2*b = 1-e) :
    relation (D f) (D f) (once F) (once G) (lower a b) (lower a b) := by
  refine ⟨onceD _ _,onceD _ _,fun x => ?_,fun y => ?_⟩
  · rw [onceRound _ _ _ h,oneStep _ _ _ _ p]
  rw [onceRound _ _ _ k,oneStep _ _ _ _ p]

include h k in
theorem twoRetract (f g : R × R) (a b c d : R) (p : f.1*a + f.2*b + (g.1*c+g.2*d) = 1-e) :
    relation (product f g) (product f g) (both F) (both G) (two a b c d) (two a b c d) := by
  refine ⟨bothD _ _ _,bothD _ _ _,fun x => ?_,fun y => ?_⟩
  · rw [bothRound _ _ _ h,twoStep _ _ _ _ _ _ _ p]
  rw [bothRound _ _ _ k,twoStep _ _ _ _ _ _ _ p]

/-- In particular a cycle in the source bounds exactly when its
forward image bounds. This uses a homotopy on the actual modules. -/
theorem reflects {l : M → M} {r : N → N}
    {H : Module.End R M} {K : Module.End R N} (u : relation l r F G H K)
    (j : ∀ a b, l (a+b) = l a + l b) {x} (z : l x = 0) :
    (∃ y, r y = F x) ↔ ∃ t, l t = x := by
  constructor
  · rintro ⟨y,p⟩
    refine ⟨H x+G y,?_⟩
    have a := u.2.2.1 x
    rw [z,map_zero,add_zero] at a
    rw [j,a,←u.2.1,p,sub_add_cancel]
  rintro ⟨t,p⟩
  exact ⟨F t,by rw [←u.1,p]⟩

end
end KSHomotopy