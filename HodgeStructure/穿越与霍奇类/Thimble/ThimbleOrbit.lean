import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Hom.Basic

namespace Thimble

variable {H R S G : Type*} [AddCommGroup H] [AddCommGroup R] [Group G]

/-- The topological input. T is the relative thimble, F the local
filling. Reversing a sign is absorbed by choosing the orientation of T. -/
structure Probe (G H : Type*) [Group G] [AddCommGroup H] where
  act : G → (H →+ H)
  mul : ∀ g h x, act (g*h) x = act g (act h x)
  F : H
  T : H
  turn : G
  unit : act turn F - F = T
  generate : AddSubgroup.closure (Set.range (fun g => act g T)) = ⊤

variable (p : Probe G H)

/-- Transport may permute the sheets. Only a preimage sheet is needed. -/
def Backward (J : S → AddSubgroup H) : Prop :=
  ∀ g s, ∃ t, ∀ x ∈ J t, p.act g x ∈ J s

theorem all_fillings {J : S → AddSubgroup H} (tr : Backward p J)
    (seed : ∀ s, p.F ∈ J s) (s : S) (g : G) : p.act g p.F ∈ J s := by
  obtain ⟨t,ht⟩ := tr g s
  exact ht _ (seed t)

theorem one_disk {J : S → AddSubgroup H} (tr : Backward p J)
    (seed : ∀ s, p.F ∈ J s) (s : S) (g : G) : p.act g p.T ∈ J s := by
  rw [← p.unit,map_sub]
  refine (J s).sub_mem ?_ (all_fillings p tr seed s g)
  have h := all_fillings p tr seed s (g * p.turn)
  rw [p.mul] at h
  exact h

theorem every_sheet {J : S → AddSubgroup H} (tr : Backward p J)
    (seed : ∀ s, p.F ∈ J s) (s : S) : J s = ⊤ := by
  apply top_unique
  rw [← p.generate,AddSubgroup.closure_le]
  rintro _ ⟨g,rfl⟩
  exact one_disk p tr seed s g

end Thimble
