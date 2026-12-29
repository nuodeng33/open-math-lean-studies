module

public import RankCompetition.TR05.JetTerminalFlexSixCone

/-!
Four permutations suffice for all cones of degrees one and two.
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

def balanced (r : ℕ) (i : Fin 6) := r/6 + if i.val < r%6 then 1 else 0

def first (r : ℕ) : Board 6 :=
  ⟨balanced r, ![2,3,0,1,5,4], ![2,3,0,1,5,4],
    ![{4},{5},{3},{2},{0},{1}]⟩

def firstShift (r : ℕ) : Board 6 :=
  ⟨balanced r, ![1,0,4,5,2,3], ![1,0,4,5,2,3],
    ![{4},{5},{0},{1},{3},{2}]⟩

def second (r : ℕ) : Board 6 :=
  ⟨balanced r, ![1,2,0,4,5,3], ![2,0,1,5,3,4],
    ![{3,4},{3,5},{4,5},{0,1},{0,2},{1,2}]⟩

def secondShift (r : ℕ) : Board 6 :=
  ⟨balanced r, ![2,3,0,1,5,4], ![2,3,0,1,5,4],
    ![{3,4},{2,5},{3,4},{2,5},{0,1},{0,1}]⟩

theorem base1_18 : (first 18).Starts 1 5 18 0 := by decide
theorem base1_31 : (first 31).Starts 1 10 31 16 := by decide
theorem base1_37 : (first 37).Starts 1 11 37 0 := by decide
theorem base1_55 : (first 55).Starts 1 15 55 0 := by decide
theorem base1_85 : (first 85).Starts 1 22 85 0 := by decide
theorem base1_38 : (first 38).Starts 1 12 38 18 := by decide
theorem base1_26 : (first 26).Starts 1 7 26 0 := by decide
theorem base1_27 : (first 27).Starts 1 8 27 0 := by decide
theorem base1_33 : (first 33).Starts 1 9 33 0 := by decide
theorem base1_16 : (first 16).Starts 1 5 16 11 := by decide
theorem base1_17 : (first 17).Starts 1 5 17 0 := by decide

theorem base1_22 : (firstShift 22).Starts 1 6 22 0 := by decide

theorem base2_24 : (second 24).Starts 2 6 24 0 := by decide
theorem base2_43 : (second 43).Starts 2 11 43 29 := by decide
theorem base2_37 : (second 37).Starts 2 9 37 0 := by decide
theorem base2_27 : (second 27).Starts 2 7 27 20 := by decide
theorem base2_33 : (second 33).Starts 2 8 33 0 := by decide
theorem base2_28 : (second 28).Starts 2 7 28 0 := by decide
theorem base2_23 : (second 23).Starts 2 6 23 0 := by decide

theorem base2_32 : (secondShift 32).Starts 2 8 32 0 := by decide

theorem short8_26 (h : 15 ≤ C) : ∃ D : Net (Fin 6), D.Flexible 8 C 26 :=
  (first 26).expand (C:=15) (by decide) h

theorem short9_31 (h : 18 ≤ C) : ∃ D : Net (Fin 6), D.Flexible 9 C 31 :=
  (first 31).expand (C:=18) (by decide) h

theorem short12_43 (h : 24 ≤ C) : ∃ D : Net (Fin 6), D.Flexible 12 C 43 :=
  (first 43).expand (C:=24) (by decide) h

end Base

end Six

end RankCompetition.TR05.Jet.Terminal
