module

public import RankCompetition.NR01.OddEnlarged
public import RankCompetition.NR01.OddShadow

/-!
# End-to-end bounds through budget twelve
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module
namespace RankCompetition.NR01.Odd

namespace Pair

variable {n : ℕ} [NeZero n] (p : Pair n 12)

theorem twelve_side_dim (hs : 111 ≤ n) : 6 ≤ finrank ℝ p.dir := by
  have h3 : 3 ≤ n := by omega
  exact Slice.twelve_dim (p.no_ray h3) p.base_pos (Fintype.card_fin 12)
    (hs.trans (p.count_le h3))

include p in
theorem sides (hs : 111 ≤ n) :
    ∃ q : Pair n 12, finrank ℝ q.flip.dir = 6 ∧ finrank ℝ q.bigDir = 7 := by
  have h3 : 3 ≤ n := by omega
  have h : ∃ q : Pair n 12, finrank ℝ q.flip.dir = 6 := by
    have h₁ := p.twelve_side_dim hs
    have h₂ := p.flip.twelve_side_dim hs
    have hsum := p.dimension_sum h3
    by_cases heq : finrank ℝ p.flip.dir = 6
    · exact ⟨p,heq⟩
    exact ⟨p.flip,by rw [flip_flip]; omega⟩
  obtain ⟨q,hq⟩ := h
  have hbig := q.enlarged_dim h3
  have hsmall := q.flip.mass_dim h3
  have hd := q.big_dim h3
  exact ⟨q,hq,by omega⟩

include p in
theorem at_most_112 (hs : 111 ≤ n) : n ≤ 112 := by
  have h3 : 3 ≤ n := by omega
  obtain ⟨q,hq,_⟩ := p.sides hs
  have hlo := q.flip.count_le h3
  exact hlo.trans (Slice.twelve_six (q.flip.no_ray h3) q.flip.base_pos
    (Fintype.card_fin 12) hq (hs.trans hlo)).1

include p in
theorem odd_impossible (hn : Odd n) (hs : 111 ≤ n) : False := by
  have h3 : 3 ≤ n := by omega
  obtain ⟨q,hq,hbig⟩ := p.sides hs
  obtain ⟨_,hcard⟩ := Slice.twelve_six (q.flip.no_ray h3) q.flip.base_pos
    (Fintype.card_fin 12) hq (hs.trans (q.flip.count_le h3))
  obtain ⟨e,_⟩ := q.big_reps h3
  have hle : n ≤ Fintype.card (Slice.Points q.bigDir q.base) := by
    simpa using Fintype.card_le_of_embedding e
  obtain ⟨hcount,hshape⟩ := Slice.twelve_seven (q.big_no_ray h3) q.base_pos
    (Fintype.card_fin 12) hbig (hs.trans hle)
  obtain ⟨M,hX,hm⟩ := q.big_picture h3
  obtain ⟨u,hu,hz,hnorm⟩ := hshape.sparse (q.big_no_ray h3) hn M
    (by rw [hcount,hbig]; omega)
  rw [hX,hm] at hnorm
  obtain ⟨x,hx⟩ := q.opposite_big h3 hu hnorm
  have himpossible := hz.trans (Finset.card_le_card hx)
  rw [hcard] at himpossible
  omega

end Pair

/-- The dimension-six vertex-count baseline for both parities. -/
theorem lower_thirteen {n r : ℕ} (hn : 113 ≤ n) (h : Factors (slack n) r) : 13 ≤ r := by
  by_contra! ht
  let : NeZero n := ⟨by omega⟩
  obtain ⟨p⟩ := Pair.of_factors (by omega) (h.pad (s := 12) (by omega))
  have hle := p.at_most_112 (by omega)
  omega

/-- In particular, the odd order 111 gains one over the vertex count. -/
theorem odd_lower_thirteen {n r : ℕ} (hn : Odd n) (hs : 111 ≤ n)
    (h : Factors (slack n) r) : 13 ≤ r := by
  by_contra! ht
  let : NeZero n := ⟨hn.pos.ne'⟩
  obtain ⟨p⟩ := Pair.of_factors (by omega) (h.pad (s := 12) (by omega))
  exact p.odd_impossible hn hs

theorem lower_111 {r : ℕ} (h : Factors (slack 111) r) : 13 ≤ r :=
  odd_lower_thirteen ⟨55,rfl⟩ le_rfl h

theorem bounds_111 : Exact 111 13 ∨ Exact 111 14 := by
  have hupper : Factors (slack 111) 14 := by
    have h := upper 111 (by decide)
    rwa [show prediction 111 = 14 by decide] at h
  by_cases h : Factors (slack 111) 13
  · exact Or.inl ⟨h, fun _ hr => lower_111 hr⟩
  · refine Or.inr ⟨hupper,?_⟩
    intro r hr
    change Factors (slack 111) r at hr
    by_contra! ht
    exact h (hr.pad (by omega))

end RankCompetition.NR01.Odd
