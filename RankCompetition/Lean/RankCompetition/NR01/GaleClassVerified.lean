module

public import RankCompetition.NR01.GaleClassSlots
public import RankCompetition.NR01.GaleClassRowsA
public import RankCompetition.NR01.GaleClassRowsB
public import RankCompetition.NR01.GaleClassRowsC
public import RankCompetition.NR01.GaleClassRowsD

/-!
# Exhaustion of the two eight-bit words
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale

namespace Classify

open Bits

theorem sweep_word {a m t : ℕ} (h : sweep a 16 = true)
    (hl : a ≤ m) (hu : m < a+16) (ht : t < 256) : accept m t = true := by
  have he := allBelow_sound h (show m-a < 16 by omega)
  have hx := allBelow_sound he ht
  simpa only [Nat.add_sub_of_le hl] using hx

theorem verified {m t : ℕ} (hm : m < 256) (ht : t < 256) : accept m t = true := by
  by_cases h0 : m < 16
  · exact sweep_word rows_0 (by omega) (by omega) ht
  by_cases h1 : m < 32
  · exact sweep_word rows_16 (by omega) (by omega) ht
  by_cases h2 : m < 48
  · exact sweep_word rows_32 (by omega) (by omega) ht
  by_cases h3 : m < 64
  · exact sweep_word rows_48 (by omega) (by omega) ht
  by_cases h4 : m < 80
  · exact sweep_word rows_64 (by omega) (by omega) ht
  by_cases h5 : m < 96
  · exact sweep_word rows_80 (by omega) (by omega) ht
  by_cases h6 : m < 112
  · exact sweep_word rows_96 (by omega) (by omega) ht
  by_cases h7 : m < 128
  · exact sweep_word rows_112 (by omega) (by omega) ht
  by_cases h8 : m < 144
  · exact sweep_word rows_128 (by omega) (by omega) ht
  by_cases h9 : m < 160
  · exact sweep_word rows_144 (by omega) (by omega) ht
  by_cases h10 : m < 176
  · exact sweep_word rows_160 (by omega) (by omega) ht
  by_cases h11 : m < 192
  · exact sweep_word rows_176 (by omega) (by omega) ht
  by_cases h12 : m < 208
  · exact sweep_word rows_192 (by omega) (by omega) ht
  by_cases h13 : m < 224
  · exact sweep_word rows_208 (by omega) (by omega) ht
  by_cases h14 : m < 240
  · exact sweep_word rows_224 (by omega) (by omega) ht
  exact sweep_word rows_240 (by omega) (by omega) ht


end Classify

end RankCompetition.NR01.Gale
