import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

/-! A generation criterion over the integers, including the case of no surviving points. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set

variable {G : Type*} [AddCommGroup G] {I : Type*}

theorem signed_generator_quotient (a : I → G)
    (gen : AddSubgroup.closure (range a) = ⊤)
    (g : G) (torsion : g + g = 0)
    (classes : ∀ i, a i = 0 ∨ a i = g ∨ a i = -g) :
    ∃ f : ZMod 2 →+ G, Function.Surjective f := by
  let u : ℤ →+ G := {
    toFun := fun n => n • g
    map_zero' := zero_zsmul g
    map_add' := fun n m => add_zsmul g n m }
  have hu : u (2 : ℕ) = 0 := by
    change ((2 : ℕ) : ℤ) • g = 0
    rw [natCast_zsmul, two_nsmul]
    exact torsion
  let f := ZMod.lift 2 ⟨u, hu⟩
  have hg : g ∈ f.range := by
    refine ⟨((1 : ℤ) : ZMod 2), ?_⟩
    change ZMod.lift 2 ⟨u, hu⟩ ((1 : ℤ) : ZMod 2) = g
    rw [ZMod.lift_coe]
    exact one_zsmul g
  have hs : range a ⊆ f.range := by
    rintro _ ⟨i, rfl⟩
    rcases classes i with h|h|h
    · rw [h]
      exact f.range.zero_mem
    · rw [h]
      exact hg
    · rw [h]
      exact f.range.neg_mem hg
  have hle : AddSubgroup.closure (range a) ≤ f.range := (AddSubgroup.closure_le _).mpr hs
  rw [gen] at hle
  exact ⟨f, fun y => hle (show y ∈ (⊤ : AddSubgroup G) from trivial)⟩

theorem reversing_classes_quotient (a : I → G)
    (gen : AddSubgroup.closure (range a) = ⊤)
    (returnSign : ∀ i, a i = -a i)
    (bridge : ∀ i j, a i ≠ 0 → a j ≠ 0 → a i = a j ∨ a i = -a j) :
    ∃ f : ZMod 2 →+ G, Function.Surjective f := by
  by_cases h : ∃ j, a j ≠ 0
  · obtain ⟨j, hj⟩ := h
    apply signed_generator_quotient a gen (a j)
    · calc
        a j + a j = -a j + a j := congrArg (fun z => z + a j) (returnSign j)
        _ = 0 := neg_add_cancel _
    · intro i
      by_cases hi : a i = 0
      · exact Or.inl hi
      · exact Or.inr (bridge i j hi hj)
  · apply signed_generator_quotient a gen 0 (zero_add _)
    exact fun i => Or.inl (Classical.byContradiction fun hi => h ⟨i, hi⟩)

#print axioms signed_generator_quotient
#print axioms reversing_classes_quotient
end MultiplicationBudget.DropUnion.Twisted481
