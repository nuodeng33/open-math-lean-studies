module

public import RankCompetition.NR01.TransferLiftFlag
public import RankCompetition.NR01.TransferMissing

/-! In each linked lift of a hypothetical counterexample there must
be at least two distinct minimal nonfaces of size at least three.
The witness is obtained from the visible positions, without an
assumption about the unmarked vertices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

open RankCompetition.NR01.Odd Odd.Gon Odd.Slice

variable {n r : ℕ} [NeZero n] {p : Pair n r} {D T : Finset (Fin r)}

def MissingFace (p : Pair n r) (D : Finset (Fin r)) :=
  3 ≤ D.card ∧ ¬Together p D ∧ ∀ S, S ⊂ D → Together p S

lemma find_missing (hp : PairwiseTogether p T) (ht : ¬Together p T) :
    ∃ D ⊆ T, MissingFace p D := by
  let S := T.powerset.filter fun U => ¬Together p U
  have hs : T ∈ S := mem_filter.mpr ⟨mem_powerset_self _,ht⟩
  obtain ⟨D,hd,hm⟩ := S.exists_min_image card ⟨T,hs⟩
  obtain ⟨hd,he⟩ := mem_filter.mp hd
  have h₀ := mem_powerset.mp hd
  refine ⟨D,h₀,?_,he,?_⟩
  · by_contra! hh
    apply he
    rcases Nat.eq_zero_or_pos D.card with h|h
    · rw [card_eq_zero.mp h]
      obtain ⟨z,_⟩ := vertex_above (show Feasible p.dir p.base p.base from
        ⟨by simp,fun i => (p.base_pos i).le⟩)
      exact ⟨z,empty_subset _⟩
    rcases (show D.card = 1 ∨ D.card = 2 by omega) with h₁|h₂
    · obtain ⟨i,rfl⟩ := card_eq_one.mp h₁
      have hi := h₀ (mem_singleton_self i)
      simpa using hp i hi i hi
    obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp h₂
    exact hp i (h₀ (by simp)) j (h₀ (by simp))
  intro U hU
  by_contra he'
  have hu : U ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (hU.1.trans h₀),he'⟩
  exact (card_lt_card hU).not_ge (hm U hu)

theorem two_missing_faces (p : Pair n r) (hn : 3 ≤ n) (hr : r < prediction n) :
    ∃ D E, MissingFace p D ∧ MissingFace p E ∧ D ≠ E := by
  obtain ⟨e,h⟩ := p.representatives hn
  have he : Visible p e := h
  have hm := he.masks hn
  have hv (k) (j : Fin n) : 0 ≤ (e j).val k := (e j).property.1.2 k
  obtain ⟨x,i,hi,hx⟩ := hm.obstruction hn hv (he.matrix hn) hr
  have ha : CanAdd (selected p e) x i := ⟨hi,hx⟩
  obtain ⟨hp,ht⟩ := he.selected_extension hn ha
  obtain ⟨D,_,hD⟩ := find_missing hp ht
  have hq (j : Fin n) : ¬ D ⊆ selected p e j := fun he => hD.2.1 ⟨e j,he⟩
  obtain ⟨y,j,hy,hm'⟩ := hm.avoid hn hv (he.matrix hn) hr hD.1 hq
  obtain ⟨hp',ht'⟩ := he.selected_extension hn hy
  obtain ⟨E,hE,hE'⟩ := find_missing hp' ht'
  exact ⟨D,E,hD,hE',fun hde => hm' (hde.symm ▸ hE)⟩

theorem lower_at_most_one (p : Pair n r) (hn : 3 ≤ n)
    (h : ∀ D E, MissingFace p D → MissingFace p E → D = E) :
    prediction n ≤ r := by
  by_contra! hr
  obtain ⟨D,E,hD,hE,ne⟩ := two_missing_faces p hn hr
  exact ne (h D E hD hE)

theorem necessary_two_sided (hn : 3 ≤ n) (hf : Factors (slack n) r)
    (hr : r < prediction n) :
    ∃ p : Pair n r, (∃ D E, MissingFace p D ∧ MissingFace p E ∧ D ≠ E) ∧
      ∃ D E, MissingFace p.flip D ∧ MissingFace p.flip E ∧ D ≠ E := by
  obtain ⟨p⟩ := Pair.of_factors hn hf
  exact ⟨p,two_missing_faces p hn hr,two_missing_faces p.flip hn hr⟩

end RankCompetition.NR01.Transfer
