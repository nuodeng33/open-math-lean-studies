module

public import RankCompetition.TR05.JetTerminalFlexFiveBands
public import RankCompetition.TR05.JetTerminalFlexFiveTop
public import RankCompetition.TR05.JetTerminalFlexCosts
public import RankCompetition.TR05.JetTerminalNetStrip

/-!
Five coefficient rows with C at least B+5. The arithmetic uses the actual
integer rank and does not need an increase in the total length.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Five

variable {B C r n j w s m k u l x y a b g : ℕ}

theorem network (hb : 5 ≤ B) (hc : B+5 ≤ C) (hr : 5*B+2 ≤ 2*r)
    (hd : r*(B+C+3) ≤ 5*B*C) (hlt : C < r) (he : ¬ (B=5 ∧ C=15)) :
    ∃ D : Net (Fin 5), D.Flexible B C r := by
  rcases lt_or_ge (3*r) (10*B-5) with h|h
  · exact one hb hc hd hr h
  rcases lt_or_ge (4*r) (15*B-10) with h'|h'
  · apply two hb hc hd h h'
    rintro ⟨rfl,rfl⟩
    omega
  rcases lt_or_ge (4*r) (15*B-5) with h''|h''
  · exact three hb hlt hd h' h'' (by omega)
  have hh : r*(5+B+C-2) ≤ 5*B*C := by
    rw [show 5+B+C-2=B+C+3 by omega]
    exact hd
  have hs : (5-1)*(5*B-r) ≤ 5*(5+B-4) := by omega
  obtain ⟨D,hD⟩ := Net.strip (by decide : 4≤5) hb (by omega : B ≤ C) hlt hh hs
  exact ⟨D,hD.flexible⟩

end Five

theorem five_exact {B C r : ℕ} (hb : 5 ≤ B) (hc : B+5 ≤ C)
    (hr : r=5*B*C/(B+C+3)) (hlt : C < r) (he : ¬ (B=5 ∧ C=15)) :
    ∃ D : Net (Fin 5), D.Flexible B C r := by
  rcases Five.lower hb hc hr with h|⟨rfl,rfl⟩
  · apply Five.network hb hc h _ hlt he
    rw [hr]
    exact Nat.div_mul_le_self _ _
  exact Five.Short.small_5 (by omega)

theorem five {B C r : ℕ} (hb : 5 ≤ B) (hc : B+5 ≤ C)
    (hr : r=5*B*C/(B+C+3)) (hlt : C < r) (he : ¬ (B=5 ∧ C=15)) :
    ∃ m, r ≤ m ∧ ∃ D : Net (Fin 5), D.Flexible B C m :=
  ⟨r,le_rfl,five_exact hb hc hr hlt he⟩

theorem five_edge {B C r : ℕ} (hb : 5 ≤ B) (hc : C=B+4)
    (hr : r=5*B*C/(B+C+3)) (hs : B=5 ∨ (B≤12 ∧ B%2=0)) :
    ∃ D : Net (Fin 5), D.Flexible B C r := by
  subst C r
  rcases (show B=5 ∨ B=6 ∨ B=8 ∨ B=10 ∨ B=12 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact Five.Short.small_5 le_rfl
  · exact (Five.Base.first 15).realize (by decide)
  · exact (Five.Base.first 20).realize (by decide)
  · exact (Five.Base.first 25).realize (by decide)
  · exact (Five.Base.first 30).realize (by decide)

end RankCompetition.TR05.Jet.Terminal
