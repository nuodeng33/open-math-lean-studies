module

public import StructureCompetition.Physical45.Realized

/-! NIL-PHYSICAL-44. Counting distinct ordinary degree-20 factors in every nonempty confirmed box. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps Set Transition45
open scoped Polynomial
noncomputable section

namespace Center

variable {y : Center} {χ : Normal → Marks45.Chart}
  {K : Set Normal} {P : Ambient} {r δ : ℝ} {m : ℕ}

lemma Realized.factor_injective (h : y.Realized χ K m δ P r) (hd : 0 < δ) :
    InjOn (y.actualFactor χ P r) (y.actualRoots χ K P r) := by
  intro x hx z hz eq
  by_contra ne
  have hh := h.apart x hx z hz ne
  rw [eq,dist_self] at hh
  exact (not_lt_of_ge (by positivity)) hh

theorem Realized.factor_count (h : y.Realized χ K m δ P r) (hd : 0 < δ) :
    (y.actualFactor χ P r '' y.actualRoots χ K P r).ncard = m :=
  (InjOn.ncard_image (h.factor_injective hd)).trans h.count

lemma Realized.has_program (h : y.Realized χ K m δ P r) (hm : 0 < m) :
    (y.raw P r).natDegree = 44 ∧
    ∃ R, PencilSelection.Program PencilSelection.initial 7 R ∧ y.raw P r ∈ R := by
  have hs : (y.actualRoots χ K P r).Nonempty :=
    (ncard_pos h.finite).mp (h.count.symm ▸ hm)
  obtain ⟨x,hx⟩ := hs
  exact h.programs x hx

theorem Realized.factor_dist (h : y.Realized χ K m δ P r)
    {x z : Factor} (hx : x ∈ y.actualFactor χ P r '' y.actualRoots χ K P r)
    (hz : z ∈ y.actualFactor χ P r '' y.actualRoots χ K P r) (ne : x ≠ z) :
    δ / (‖y.observe‖+1) < dist x z := by
  obtain ⟨i,hi,rfl⟩ := hx
  obtain ⟨j,hj,rfl⟩ := hz
  exact h.apart i hi j hj (fun eq => ne (eq ▸ rfl))

end Center

end
end StructureCompetition.Physical45
