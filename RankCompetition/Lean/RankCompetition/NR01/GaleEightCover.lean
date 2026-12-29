module

public import RankCompetition.NR01.GaleEightPerm
public import RankCompetition.NR01.GaleEightMarked

/-! A successful catalogue lookup transports all available spokes and all cuts. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

open RankCompetition.NR01.Odd Odd.Gon Transfer


open Classify

variable {r m d i : ℕ} {s : Label r → Bool} {t : Label r → ℝ}

theorem move_eq (hr : r = 7 ∨ r = 8) (d x : ℕ) :
    decode r (shifted r d x) = (decode r x).image (perm hr d) := by
  ext i
  simp only [decode,mem_filter,mem_univ,true_and,shifted,collect_iff,mem_image]
  constructor
  · rintro ⟨j,hj,h⟩
    by_cases hx : x.testBit j = true
    · simp only [hx,↓reduceIte,bit_iff] at h
      exact ⟨⟨j,hj⟩,hx,Fin.ext h⟩
    simp [hx] at h
  rintro ⟨j,hj,rfl⟩
  exact ⟨j.val,j.isLt,by rw [ite_eq_left hj,bit_iff,sent]⟩

theorem listed (hr : r = 7 ∨ r = 8) {z : Roster}
    (h : (includes r d z).testBit (10*i) = true) :
    ∃ j < z.size, decode r (raw i) = (decode r (z.entry j)).image (perm hr d) := by
  rw [includes,collect_iff] at h
  obtain ⟨j,hj,he⟩ := h
  have hh := include_read (shifted r d (z.entry j)) i he
  exact ⟨j,hj,(congrArg (decode r) hh).trans (move_eq hr d (z.entry j))⟩

structure Covers (s : Label r → Bool) (t : Label r → ℝ) (z : Roster)
    (π : Equiv.Perm (Label r)) : Prop where
  spoke : ∀ U, Spoke s t U → ∃ j < z.size, U = (decode r (z.entry j)).image π
  cuts : ∀ X Y, Cut (ink r z) X Y → Cut s (X.image π) (Y.image π)

theorem covered (hr : r = 7 ∨ r = 8) (hm : m < 256) (hd : d < 256)
    (hc : Colors s m) (he : Ties t d)
    {cutoff count : ℕ} {book : ℕ → Roster} {hint : ℕ → ℕ → ℕ}
    (ha : fits r cutoff count book hint m d = true) (hl : cutoff ≤ mask r m d % 1023) :
    ∃ j < count, ∃ π, Covers s t (book j) π := by
  simp only [fits,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq] at ha
  obtain ⟨⟨⟨hj,hd'⟩,hp⟩,hx⟩ := ha.resolve_left (not_lt.mpr hl)
  refine ⟨_,hj,perm hr (hint m d % 32),?_⟩
  constructor
  · intro U hU
    obtain ⟨i,_,hi,hbit⟩ := Small.marked (by omega) hm hd hc he hU
    rw [← hi]
    exact Small.listed hr (z := book _) (i := i) (d := hint m d % 32)
      (bit_covered hx hbit)
  intro X Y h
  exact Small.carry_cut (perm hr _) (Small.relation hr hc hd' (z := book _) hp) h

end RankCompetition.NR01.Gale.Small
