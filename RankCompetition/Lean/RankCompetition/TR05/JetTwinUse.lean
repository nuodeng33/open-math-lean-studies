module

public import RankCompetition.TR05.JetTwinSelect
public import RankCompetition.TR05.JetTwinAtlas
public import RankCompetition.TR05.JetCircuitEqual

/-!
A certified allocation in either orientation produces a full frame on the original three axes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Twin
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
variable {d t k r c : ℕ} {n : Fin d → ℕ} {S T : Finset (Fin d)} {p : Full n} {i : Fin d}

open Replicate Circuit Plane

theorem enlarge {l : ℕ} (h : ExistsAt p S t k) (hl : k ≤ l) : ExistsAt p S t l := by
  obtain ⟨I,U,b,hb,he,hk,hh,hf⟩ := h
  exact ⟨I,U,b,hb,he,hk.trans hl,hh,hf⟩

theorem use_schedule (p : Full n) (hn : ∀ j, 2 ≤ n j) (B : Three S)
    (hx : n B.x ≤ n B.y) {I : Type} [Fintype I] (he : Fintype.card I = n B.z)
    {L : Layout I} (h : L.Valid (n B.x) (n B.y) t) :
    ExistsAt p S t (Fintype.card L.Labels) := by
  refine ⟨L.Labels,inferInstance,L.width,h.width_pos,h.width_add,le_rfl,?_,?_⟩
  · rw [Layout.label_count]
    exact h.fewer
  rw [frame_iff _ h.width_pos,h.width_add,card_coord]
  exact schedule_fit B p (hn _) hx he h

theorem use_either (p : Full n) (hn : ∀ j, 2 ≤ n j) (B : Three S)
    (hx : n B.x ≤ n B.y) (h : Check.Placed (n B.x) (n B.y) (n B.z)
      (n B.x*n B.y*n B.z/(n B.x+n B.y+n B.z-2))) :
    ExistsAt p S ((∏ j ∈ S, n j)/((∑ j ∈ S, (n j-1))+1)) (2*n B.z) := by
  rcases h with ⟨I,U,L,hc,H⟩ | h
  · obtain ⟨he,hf⟩ := MaxAxis.three_dims n B
    have ha := hn B.x
    have hz := hn B.z
    have h₀ : (∑ j ∈ S, (n j-1))+1 = n B.x+n B.y+n B.z-2 := by rw [he]; omega
    rw [hf,h₀]
    apply enlarge (use_schedule p hn B hx hc H)
    rw [Layout.label_count]
    refine (sum_le_sum (s:=univ) (g:=fun _ => 2) (fun i _ => ?_)).trans ?_
    · unfold Layout.multiplicity
      split <;> omega
    simp [hc,mul_comm]
  exact Replicate.of_pair p hn B hx h

def budget (a b : ℕ) := if b ≤ a+4 then 2*b else 2*a

theorem at_top (p : Full n) (hn : ∀ j, 2 ≤ n j) (B : Three S)
    (he : n B.x = n B.y) (ha : n B.z ≤ n B.y) (hb : 5 ≤ n B.y)
    (h₆ : n B.z ≠ 6 ∨ n B.y ≠ 6) :
    ExistsAt p S (Check.top (n B.z) (n B.y)) (budget (n B.z) (n B.y)) := by
  have hc : Check.Either (n B.z) (n B.y) (Check.top (n B.z) (n B.y)) := by
    rcases ha.eq_or_lt with hl|hl
    · rw [hl,Check.top,show n B.y*n B.y*n B.y = n B.y^3 by ring,show n B.y+n B.y+n B.y=3*n B.y by omega]
      exact Or.inl (Or.inl (scheduled_equal hb (by omega)))
    exact Check.known (hn _) hl (by omega)
  have h₀ := hn B.z
  obtain ⟨hh,hf⟩ := ordinary_bound hn B he
  have ht : (∑ j ∈ S, (n j-1))+1 = n B.y+n B.y+n B.z-2 := by omega
  rw [Check.top,← hf,← ht]
  rcases hc with h | ⟨hl,h⟩
  · refine enlarge (use_either p hn B he.le ?_) ?_
    · rw [he];exact h
    unfold budget;split <;> omega
  let B' := MaxAxis.flip12 (MaxAxis.flip23 B)
  refine enlarge (use_either p hn B' (show n B.z ≤ n B.x by omega) ?_) ?_
  · change Check.Placed (n B.z) (n B.x) (n B.y)
      (n B.z*n B.x*n B.y/(n B.z+n B.x+n B.y-2))
    rw [he,show n B.z*n B.y*n B.y=n B.y*n B.y*n B.z by ring,
      show n B.z+n B.y+n B.y=n B.y+n B.y+n B.z by omega]
    exact h
  change 2*n B.y ≤ _
  rw [budget,ite_eq_left hl]

end Twin

end RankCompetition.TR05.Jet
