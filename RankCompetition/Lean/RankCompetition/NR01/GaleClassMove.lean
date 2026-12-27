module

public import RankCompetition.NR01.GaleClassOrient

/-!
# Reading a covering catalogue proposal
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale

namespace Classify

open Bits

variable {s : Label → Bool} {t : Label → ℝ} {m d x i : ℕ}

theorem move_eq (d x : ℕ) :
    unpack (move d x) = (unpack x).image (perm d) := by
  ext i
  simp only [unpack,mem_filter,mem_univ,true_and,move,collect_iff,mem_image]
  constructor
  · rintro ⟨j,hj,h⟩
    by_cases hx : x.testBit j = true
    · simp only [hx,↓reduceIte,bit_iff] at h
      exact ⟨⟨j,hj⟩,hx,Fin.ext h⟩
    simp [hx] at h
  rintro ⟨j,hj,rfl⟩
  exact ⟨j.val,j.isLt,by rw [ite_eq_left hj,bit_iff,sent]⟩

theorem include_read (u i : ℕ) (h : (includeFace u).testBit (10*i) = true) :
    raw i = u := by
  simp only [includeFace] at h
  split at h
  next h₁ =>
    have he := (bit_iff _ _).mp h
    have hi := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 10) he
    exact (congrArg raw hi).symm.trans (beq_iff_eq.mp h₁)
  simp at h

theorem listed {z : Roster} (h : (inventory d z).testBit (10*i) = true) :
    ∃ j < z.size, unpack (raw i) = (unpack (z.entry j)).image (perm d) := by
  rw [inventory,collect_iff] at h
  obtain ⟨j,hj,he⟩ := h
  have hh := include_read (move d (z.entry j)) i he
  exact ⟨j,hj,(congrArg unpack hh).trans (move_eq d (z.entry j))⟩

structure Covers (s : Label → Bool) (t : Label → ℝ) (z : Roster)
    (π : Equiv.Perm Label) : Prop where
  spoke : ∀ U, Spoke s t U → ∃ j < z.size, U = (unpack (z.entry j)).image π
  cuts : ∀ X Y, Cut z.color X Y → Cut s (X.image π) (Y.image π)


end Classify

end RankCompetition.NR01.Gale
