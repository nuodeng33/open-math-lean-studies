import CurveScanMatrix
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Basic

namespace CurveScan
variable {G V : Type*} [Group G] [MulAction G V]

theorem decompose (H : Subgroup G) (g : G) :
    ∃ h : H, g = (Quotient.out (g : G ⧸ H)) * h.val := by
  let a := Quotient.out (g : G ⧸ H)
  have ha : (a : G ⧸ H) = (g : G ⧸ H) := Quotient.out_eq _
  have he : a⁻¹ * g ∈ H := QuotientGroup.eq.mp ha
  exact ⟨⟨a⁻¹*g, he⟩, (mul_inv_cancel_left a g).symm⟩

theorem from_subgroup (H : Subgroup G) [H.FiniteIndex] (x : V)
    (h : (MulAction.orbit H x).Finite) :
    (MulAction.orbit G x).Finite := by
  have : Finite (MulAction.orbit H x) := h
  let f : (G ⧸ H) × (MulAction.orbit H x) → V :=
    fun t => Quotient.out t.1 • t.2.val
  apply (Set.finite_range f).subset
  intro y hy
  obtain ⟨g,rfl⟩ := hy
  obtain ⟨u,he⟩ := decompose H g
  refine ⟨((g : G ⧸ H), ⟨u • x, ⟨u,rfl⟩⟩),?_⟩
  change Quotient.out (g : G ⧸ H) • (u.val • x) = g • x
  rw [← mul_smul, ← he]

theorem finite_iff (H : Subgroup G) [H.FiniteIndex] (x : V) :
    (MulAction.orbit H x).Finite ↔ (MulAction.orbit G x).Finite := by
  refine ⟨from_subgroup H x, fun h => h.subset ?_⟩
  rintro _ ⟨g,rfl⟩
  exact ⟨g.val,rfl⟩

end CurveScan
