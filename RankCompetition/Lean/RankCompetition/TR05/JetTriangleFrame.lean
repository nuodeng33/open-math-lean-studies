module

public import RankCompetition.TR05.JetTriangleSetup
public import RankCompetition.TR05.JetTwinUse

/-!
Use each row list in the original order of the ambient coordinate axes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Triangle
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
variable {d t k r c : ℕ} {n : Fin d → ℕ} {S T : Finset (Fin d)} {p : Full n} {i : Fin d}

open Replicate Circuit Plane
def stock (a b c : ℕ) := if a ≤ c+4 then 2*b else 2*c

theorem straight (p : Full n) (hn : ∀ j, 2 ≤ n j) (B : Three S)
    (hab : n B.x ≤ n B.y) (h : Twin.Check.plain (n B.x) (n B.y) (n B.z) t = true) :
    ExistsAt p S t (n B.z) := by
  obtain ⟨L,hL,hx⟩ := Twin.Check.rows_plain h
  apply Twin.enlarge (Twin.use_schedule p hn B hab (Fintype.card_fin _) hL)
  rw [Layout.label_count]
  simp [Layout.multiplicity,hx]

theorem fit (p : Full n) (hn : ∀ j, 2 ≤ n j) (B : Three S)
    (hab : n B.x ≤ n B.y) (hca : n B.z ≤ n B.x)
    (h : Choice (n B.x) (n B.y) (n B.z) (top (n B.x) (n B.y) (n B.z))) :
    ExistsAt p S ((∏ j ∈ S, n j)/((∑ j ∈ S, (n j-1))+1))
      (stock (n B.x) (n B.y) (n B.z)) ∨ (n B.x=8 ∧ n B.y=9 ∧ n B.z=8) := by
  rcases h with h|⟨h₀,h|h⟩|h
  · left
    apply Twin.enlarge (Twin.use_either p hn B hab h)
    unfold stock
    split <;> omega
  · left
    let B' := MaxAxis.flip12 (MaxAxis.flip23 (MaxAxis.flip12 B))
    refine Twin.enlarge (Twin.use_either p hn B' (show n B.z ≤ n B.y by omega) ?_) ?_
    · change Twin.Check.Placed (n B.z) (n B.y) (n B.x)
        (n B.z*n B.y*n B.x/(n B.z+n B.y+n B.x-2))
      rw [show n B.z*n B.y*n B.x = n B.x*n B.y*n B.z by ring,
        show n B.z+n B.y+n B.x=n B.x+n B.y+n B.z by omega]
      exact h
    change 2*n B.x ≤ _
    rw [stock,ite_eq_left h₀]
    omega
  · left
    let B' := MaxAxis.flip12 (MaxAxis.flip23 B)
    refine Twin.enlarge (Twin.use_either p hn B' hca ?_) ?_
    · change Twin.Check.Placed (n B.z) (n B.x) (n B.y)
        (n B.z*n B.x*n B.y/(n B.z+n B.x+n B.y-2))
      rw [show n B.z*n B.x*n B.y = n B.x*n B.y*n B.z by ring,
        show n B.z+n B.x+n B.y=n B.x+n B.y+n B.z by omega]
      exact h
    change 2*n B.y ≤ _
    rw [stock,ite_eq_left h₀]
  exact .inr ⟨h.1,h.2.1,h.2.2.1⟩

theorem at_top (p : Full n) (hn : ∀ j, 2 ≤ n j) (B : Three S)
    (hc : 3 ≤ n B.z) (hca : n B.z ≤ n B.x) (hab : n B.x < n B.y)
    (hw : n B.y+2 ≤ n B.x+n B.z) (h : Covered 2 240) :
    ExistsAt p S ((∏ j ∈ S, n j)/((∑ j ∈ S, (n j-1))+1))
      (stock (n B.x) (n B.y) (n B.z)) ∨ (n B.x=8 ∧ n B.y=9 ∧ n B.z=8) :=
  fit p hn B hab.le hca (from_table h hc hca hab hw)

end Triangle

end RankCompetition.TR05.Jet
