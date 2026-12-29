module

public import RankCompetition.TR05.JetTerminalFlexFiveBoard

/-!
Explicit short lists for the isolated small pairs. Only the inequalities at
the smallest indicated last dimension have to be checked.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Five

variable {B C r n j w s m k u l x y a b g : ℕ}

namespace Short

def edge (q : ℕ) : Board :=
  ⟨![q+1,q+1,q+1,2,2], ![1,0,3,4,2], ![1,0,4,2,3],
    ![{3},{4},∅,{0},{1}]⟩

def middle : Board :=
  ⟨![4,4,4,3,2], ![1,0,4,2,3], ![1,0,3,4,2], ![{3},{4},∅,{0},{1}]⟩

def top : Board :=
  ⟨![5,5,5,3,3], ![1,2,0,4,3], ![2,0,1,4,3], ![{3},{4},{4},{0,1},{2}]⟩

def two : Board :=
  ⟨![5,5,5,4,3], ![2,0,1,4,3], ![1,2,0,4,3], ![{1,3},{2,4},{4},{0},{0}]⟩

def wide : Board :=
  ⟨![7,7,5,5,3], ![3,0,1,4,2], ![1,2,4,0,3], ![{2},{4},{3},∅,∅]⟩

theorem small_5 (h : 9 ≤ C) : ∃ D : Net (Fin 5), D.Flexible 5 C 13 :=
  (edge 2).expand (C:=9) (by decide) h

theorem small_6a (h : 11 ≤ C) : ∃ D : Net (Fin 5), D.Flexible 6 C 16 :=
  (edge 3).expand (C:=11) (by decide) h

theorem small_6b (h : 12 ≤ C) : ∃ D : Net (Fin 5), D.Flexible 6 C 17 :=
  middle.expand (C:=12) (by decide) h

theorem small_7a (h : 15 ≤ C) : ∃ D : Net (Fin 5), D.Flexible 7 C 21 :=
  top.expand (C:=15) (by decide) h

theorem small_7b (h : 17 ≤ C) : ∃ D : Net (Fin 5), D.Flexible 7 C 22 :=
  two.expand (C:=17) (by decide) h

theorem small_9 (h : 18 ≤ C) : ∃ D : Net (Fin 5), D.Flexible 9 C 27 :=
  wide.expand (C:=18) (by decide) h

end Short

end Five

end RankCompetition.TR05.Jet.Terminal
