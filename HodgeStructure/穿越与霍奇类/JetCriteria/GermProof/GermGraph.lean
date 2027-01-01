import GermParams

open PowerSeries
namespace Germ
namespace Chart

variable {K : Type*} [Field K] [CharZero K] (A B : Chart K)

noncomputable def graph : K⟦X⟧ :=
  ((A.series A.available.choose).substInvOfIsUnit A.available.choose_spec).subst
    (B.series A.available.choose)

theorem graph_zero : constantCoeff (A.graph B) = 0 :=
  constantCoeff_subst_eq_zero (B.at_zero _) _
    (PowerSeries.constantCoeff_substInvOfIsUnit _ A.available.choose_spec)

namespace Pull
variable {A B} {x y : K⟦X⟧} {b c : ℕ} (H : A.Pull B x y b c)

include H

theorem identical (i : Bool) : (A.series i).subst x = (B.series i).subst y := by
  rw [H.eq i, H.same, div_self (Nat.cast_ne_zero.mpr H.cp), one_pow, map_one, one_mul]

theorem onGraph : x = (A.graph B).subst y := by
  unfold graph
  rw [PowerSeries.subst_comp_subst_apply
       (HasSubst.of_constantCoeff_zero' (B.at_zero _))
       (HasSubst.of_constantCoeff_zero' H.yc), ← H.identical,
       compose _ x (A.at_zero _) A.available.choose_spec H.xb]

theorem unitGraph : IsUnit (coeff 1 (A.graph B)) := by
  apply unit_of_order (A.graph B) y c H.cp (A.graph_zero B) H.yc H.yo
  rw [← H.onGraph, H.xo, H.same]

/-- The comparison series is selected by A and B alone. The same
    graph and its inverse work for every compatible parametrization. -/
theorem single :
    b = c ∧ IsUnit (coeff 1 (A.graph B)) ∧
    ∃ g : K⟦X⟧, constantCoeff g = 0 ∧
        g.subst (A.graph B) = X ∧ (A.graph B).subst g = X ∧
        ∀ x' y' : K⟦X⟧, ∀ b' c' : ℕ, A.Pull B x' y' b' c' →
           b' = c' ∧ x' = (A.graph B).subst y' ∧ y' = g.subst x' := by
  refine ⟨H.same, H.unitGraph, (A.graph B).substInvOfIsUnit H.unitGraph,
    constantCoeff_substInvOfIsUnit _ H.unitGraph,
    subst_substInvOfIsUnit_left _ (A.graph_zero B) H.unitGraph,
    subst_substInvOfIsUnit_right _ (A.graph_zero B) H.unitGraph, ?_⟩
  intro x' y' b' c' h
  refine ⟨h.same,h.onGraph,?_⟩
  rw [h.onGraph,compose _ _ (A.graph_zero B) H.unitGraph h.yc]

end Pull
end Chart
end Germ
