import TrioCost

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]

theorem trioPositive (i : Fin 3) : 1 ≤ tripleM i := by
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl <;> decide

theorem trioSmall {s : Set (Fin 3)} {L : ℤ}
    (hl : L ≤ 212) (ha : Arises tripleM s L) : s = Set.univ ∧ 136 < L := by
  obtain ⟨t,⟨hn,hs⟩,he,hc⟩ := ha
  rw [threeCost] at hc
  obtain ⟨h,h1,_⟩ := threeBounds _ _ _ ((threeGap t).mp he) (threeNonzero hn) (hc.trans_le hl)
  refine ⟨Set.eq_univ_of_forall ?_,h1.trans_lt hc⟩
  intro i
  by_contra hi
  have hz := hs i hi
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
  · exact h.1 hz
  · exact h.2.1 hz
  · exact h.2.2 hz

theorem firstThree (L : ℤ) :
    layout tripleM Set.univ (L+1) ↔ 136 ≤ L := by
  rw [← realizeLayout trioPositive]
  constructor
  · intro h
    by_cases hl : L+1 ≤ 212
    · exact Int.lt_add_one_iff.mp (trioSmall hl h).2
    · omega
  · intro hl
    let t : Fin 3 → ℤ := ![1,-2,1]
    have hn : t 0 = 1 := rfl
    have hz : t ≠ 0 := by intro he; rw [he,Pi.zero_apply] at hn; contradiction
    have he : dot (gap tripleM) t = 0 := (threeGap _).mpr (by unfold t; decide)
    have hc : cost (slots tripleM) t = 136 := by rw [threeCost]; unfold t; decide
    exact ⟨t,⟨hz,fun i hi => (hi (Set.mem_univ i)).elim⟩,he,by omega⟩

theorem firstProper (L : ℤ) :
    (∃ s : Set (Fin 3), s ≠ Set.univ ∧ layout tripleM s (L+1)) ↔ 212 ≤ L := by
  constructor
  · rintro ⟨s,hne,h⟩
    by_contra! hl
    exact hne (trioSmall (by omega) ((realizeLayout trioPositive).mpr h)).1
  · intro hl
    let t : Fin 3 → ℤ := ![5,-3,0]
    have hn : t 0 = 5 := rfl
    have hz : t ≠ 0 := by intro he; rw [he,Pi.zero_apply] at hn; contradiction
    have he : dot (gap tripleM) t = 0 := (threeGap _).mpr (by unfold t; decide)
    have hc : cost (slots tripleM) t = 212 := by rw [threeCost]; unfold t; decide
    refine ⟨{i | i ≠ (2 : Fin 3)},?_,(realizeLayout trioPositive).mp ⟨t,⟨hz,?_⟩,he,by omega⟩⟩
    · intro h
      have hi : (2 : Fin 3) ∈ {i | i ≠ (2 : Fin 3)} := h.symm ▸ Set.mem_univ _
      exact hi rfl
    · intro i hi
      have h : i = 2 := not_not.mp hi
      subst i
      rfl

end
end FiniteHodge
