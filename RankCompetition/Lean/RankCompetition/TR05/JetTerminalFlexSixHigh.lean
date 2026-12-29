module

public import RankCompetition.TR05.JetTerminalFlexSixBase

/-!
Regular degree three and four families use fixed permutations.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Six

variable {A B C r n j w s m k u l x y a b g : ℕ}

namespace Base

def third (r : ℕ) : Board 6 :=
  ⟨balanced r, ![1,0,3,2,5,4], ![1,0,3,2,5,4],
    ![{2,3,4},{2,3,5},{0,4,5},{1,4,5},{0,1,2},{0,1,3}]⟩

def fourth (r : ℕ) : Board 6 :=
  ⟨balanced r, ![3,4,5,0,1,2], ![3,4,5,0,1,2],
    ![{1,2,4,5},{0,2,3,5},{0,1,3,4},{1,2,4,5},{0,2,3,5},{0,1,3,4}]⟩

theorem base3_30 : (third 30).Starts 3 7 30 0 := by decide
theorem base3_43 : (third 43).Starts 3 10 43 36 := by decide
theorem base3_49 : (third 49).Starts 3 11 49 0 := by decide
theorem base3_56 : (third 56).Starts 3 13 56 44 := by decide
theorem base3_44 : (third 44).Starts 3 10 44 0 := by decide
theorem base3_39 : (third 39).Starts 3 9 39 0 := by decide
theorem base3_34 : (third 34).Starts 3 8 34 0 := by decide
theorem base3_47 : (third 47).Starts 3 11 47 38 := by decide
theorem base3_53 : (third 53).Starts 3 12 53 0 := by decide

theorem base4_31 : (fourth 31).Starts 4 7 31 0 := by decide
theorem base4_26 : (fourth 26).Starts 4 6 26 0 := by decide
theorem base4_21 : (fourth 21).Starts 4 5 21 0 := by decide
theorem base4_16 : (fourth 16).Starts 4 4 16 0 := by decide
theorem base4_83 : (fourth 83).Starts 4 18 83 74 := by decide

theorem short7_29 (h : 25 ≤ C) : ∃ D : Net (Fin 6), D.Flexible 7 C 29 :=
  (third 29).expand (C:=25) (by decide) h

theorem short8_35 (h : 33 ≤ C) : ∃ D : Net (Fin 6), D.Flexible 8 C 35 :=
  (fourth 35).expand (C:=33) (by decide) h

theorem short13_59 (h : 53 ≤ C) : ∃ D : Net (Fin 6), D.Flexible 13 C 59 :=
  (fourth 59).expand (C:=53) (by decide) h

end Base

end Six

end RankCompetition.TR05.Jet.Terminal
