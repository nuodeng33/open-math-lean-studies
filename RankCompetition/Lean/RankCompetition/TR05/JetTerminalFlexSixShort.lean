module

public import RankCompetition.TR05.JetTerminalFlexSixHigh

/-!
Short lists for isolated boundary pairs. Their widths are checked at the
smallest last dimension required in the respective branch.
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

def end6_19 : Board 6 :=
  ⟨![4,3,3,3,3,3], ![1,0,3,2,5,4], ![1,0,3,2,5,4],
    ![{2},{3},∅,{1},∅,∅]⟩

def end6_20 : Board 6 :=
  ⟨![4,4,3,3,3,3], ![1,0,3,2,5,4], ![1,0,3,2,5,4],
    ![{2},{3},∅,∅,∅,∅]⟩

def end6_21 : Board 6 :=
  ⟨![4,4,4,3,3,3], ![1,0,3,2,5,4], ![1,0,3,2,5,4],
    ![{3},{5},{4},{4},∅,{2}]⟩

def end7_25 : Board 6 :=
  ⟨![5,4,4,4,4,4], ![1,0,3,2,5,4], ![1,0,3,2,5,4],
    ![{3},{4},{1},{4},{2},{2}]⟩

def end8_25 : Board 6 :=
  ⟨![5,5,4,4,4,3], ![1,0,3,2,5,4], ![1,0,3,2,5,4],
    ![{4},{5},∅,∅,∅,∅]⟩

def end8_31 : Board 6 :=
  ⟨![6,6,5,5,5,4], ![1,0,3,2,5,4], ![1,0,3,2,5,4],
    ![{2,3},{2,3},{5},{5},{0},{1}]⟩

def end9_38 : Board 6 :=
  ⟨![7,7,6,6,6,6], ![1,0,3,2,5,4], ![1,0,3,2,5,4],
    ![{2,3,4},{2,3,5},{4,5},{4,5},{0,1,2},{0,1,3}]⟩

def end10_32 : Board 6 :=
  ⟨![7,7,5,5,4,4], ![1,0,3,2,5,4], ![1,0,3,2,5,4],
    ![{4},{5},∅,∅,∅,∅]⟩

def offset (q : ℕ) : Board 6 :=
  ⟨![q+1,q+1,q,q,q,q-1], ![1,2,0,4,5,3], ![2,0,1,5,3,4],
    ![{5},{4},{3},{2},{3},{0,1}]⟩

def shift (q : ℕ) : Board 6 :=
  ⟨![q+1,q+1,q,q,q,q-1], ![1,2,3,4,5,0], ![5,0,1,2,3,4],
    ![{5},{3},{4},{0},{2},{1}]⟩

theorem short6_19 (h : 12 ≤ C) : ∃ D : Net (Fin 6), D.Flexible 6 C 19 :=
  end6_19.expand (C:=12) (by decide) h

theorem short6_20 (h : 13 ≤ C) : ∃ D : Net (Fin 6), D.Flexible 6 C 20 :=
  end6_20.expand (C:=13) (by decide) h

theorem short6_21 (h : 14 ≤ C) : ∃ D : Net (Fin 6), D.Flexible 6 C 21 :=
  end6_21.expand (C:=14) (by decide) h

theorem short7_25 (h : 17 ≤ C) : ∃ D : Net (Fin 6), D.Flexible 7 C 25 :=
  end7_25.expand (C:=17) (by decide) h

theorem short8_25 (h : 14 ≤ C) : ∃ D : Net (Fin 6), D.Flexible 8 C 25 :=
  end8_25.expand (C:=14) (by decide) h

theorem short8_31 (h : 22 ≤ C) : ∃ D : Net (Fin 6), D.Flexible 8 C 31 :=
  end8_31.expand (C:=22) (by decide) h

theorem short9_38 (h : 31 ≤ C) : ∃ D : Net (Fin 6), D.Flexible 9 C 38 :=
  end9_38.expand (C:=31) (by decide) h

theorem short10_32 (h : 16 ≤ C) : ∃ D : Net (Fin 6), D.Flexible 10 C 32 :=
  end10_32.expand (C:=16) (by decide) h

theorem short10_37 (h : 23 ≤ C) : ∃ D : Net (Fin 6), D.Flexible 10 C 37 :=
  (offset 6).expand (C:=23) (by decide) h

theorem short13_49 (h : 29 ≤ C) : ∃ D : Net (Fin 6), D.Flexible 13 C 49 :=
  (offset 8).expand (C:=29) (by decide) h

theorem short16_61 (h : 35 ≤ C) : ∃ D : Net (Fin 6), D.Flexible 16 C 61 :=
  (shift 10).expand (C:=35) (by decide) h

theorem short19_73 (h : 41 ≤ C) : ∃ D : Net (Fin 6), D.Flexible 19 C 73 :=
  (shift 12).expand (C:=41) (by decide) h

end Base

end Six

end RankCompetition.TR05.Jet.Terminal
