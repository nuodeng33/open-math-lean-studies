import ThimbleOrbit
import Mathlib.Algebra.Group.Subgroup.Ker

namespace Thimble

variable {H R S G : Type*} [AddCommGroup H] [AddCommGroup R] [Group G]

variable (p : Probe G H) {K : S → Type*} [∀ s, AddCommGroup (K s)]
    (q : ∀ s, K s →+ H) (χ : ∀ s, K s →+ R)

/-- R may be the zero group for ordinary lifting, or the group
of rational periods modulo integers. -/
def good (s : S) : AddSubgroup H where
  carrier := {x | ∃ y, q s y = x ∧ χ s y = 0}
  add_mem' := by
    rintro _ _ ⟨y,rfl,hy⟩ ⟨z,rfl,hz⟩
    exact ⟨y+z,map_add _ _ _,by rw [map_add,hy,hz,add_zero]⟩
  zero_mem' := ⟨0,map_zero _,map_zero _⟩
  neg_mem' := by
    rintro _ ⟨y,rfl,hy⟩
    exact ⟨-y,map_neg _ _,by rw [map_neg,hy,neg_zero]⟩

def transport : Prop :=
  ∀ g s, ∃ t, ∃ L : K t →+ K s, ∀ x,
    q s (L x) = p.act g (q t x) ∧ χ s (L x) = χ t x

def simultaneous : Prop :=
  ∀ s, ∃ x, q s x = p.F ∧ χ s x = 0

theorem good_travels (tr : transport p q χ) : Backward p (good q χ) := by
  intro g s
  obtain ⟨t,L,hL⟩ := tr g s
  refine ⟨t,?_⟩
  rintro _ ⟨y,rfl,hy⟩
  exact ⟨L y,(hL y).1,(hL y).2.trans hy⟩

theorem full_lift (tr : transport p q χ) (h : simultaneous p q χ)
    (s : S) (x : H) : ∃ y, q s y = x ∧ χ s y = 0 := by
  change x ∈ good q χ s
  rw [every_sheet p (good_travels p q χ tr) h s]
  exact AddSubgroup.mem_top x

theorem onto_relative (tr : transport p q χ) (h : simultaneous p q χ)
    (s : S) : Function.Surjective (q s) := by
  intro x
  obtain ⟨y,hy,_⟩ := full_lift p q χ tr h s x
  exact ⟨y,hy⟩

theorem integer_periods (tr : transport p q χ) (h : simultaneous p q χ)
    (s : S) (agree : ∀ u, q s u = 0 → χ s u = 0) (x : K s) : χ s x = 0 := by
  obtain ⟨y,hy,h0⟩ := full_lift p q χ tr h s (q s x)
  have w := agree (x-y) (by rw [map_sub,hy,sub_self])
  rwa [map_sub,h0,sub_zero] at w

end Thimble
