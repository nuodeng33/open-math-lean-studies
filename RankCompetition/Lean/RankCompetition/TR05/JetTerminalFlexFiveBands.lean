module

public import RankCompetition.TR05.JetTerminalFlexFiveCone

/-!
Choose one of the two-parameter families using the residue of the rank.
The isolated endpoints use their small lists directly.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Five

variable {B C r n j w s m k u l x y a b g : ℕ}

open Base

theorem one (hb : 5 ≤ B) (hc : B+5 ≤ C) (hd : r*(B+C+3) ≤ 5*B*C)
    (hl : 5*B+2 ≤ 2*r) (hu : 3*r < 10*B-5) :
    ∃ D : Net (Fin 5), D.Flexible B C r := by
  rcases (show r%5=0 ∨ r%5=1 ∨ r%5=2 ∨ r%5=3 ∨ r%5=4 by omega) with h|h|h|h|h
  · exact apply_base a10 hc hd (by unfold Above; omega)
  · rcases (show 2*r=5*B+2 ∨ 2*r=5*B+7 ∨ 5*B+12 ≤ 2*r by omega) with h'|h'|h'
    · by_cases h₆ : B=6
      · subst B
        rw [show r=16 by omega]
        exact Short.small_6a (by omega)
      exact apply_base a21 hc hd (by unfold Above; omega)
    · by_cases h₇ : B=7
      · subst B
        have hr : r=21 := by omega
        subst r
        exact Short.small_7a (by omega)
      exact apply_base a26 hc hd (by unfold Above; omega)
    · exact apply_base a31 hc hd (by unfold Above; omega)
  · by_cases h' : 3*r+14 ≤ 10*B
    · exact apply_base a22 hc hd (by unfold Above; omega)
    by_cases he : 5*B+14 ≤ 2*r
    · exact apply_base a37 hc hd (by unfold Above; omega)
    rcases (show (B=6 ∧ r=17) ∨ (B=9 ∧ r=27) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Short.small_6b (by omega)
    · exact Short.small_9 (by omega)
  · exact apply_base a18 hc hd (by unfold Above; omega)
  · exact apply_base a14 hc hd (by unfold Above; omega)

theorem two (hb : 5 ≤ B) (hc : B+5 ≤ C) (hd : r*(B+C+3) ≤ 5*B*C)
    (hl : 10*B-5 ≤ 3*r) (hu : 4*r < 15*B-10) (he : ¬ (B=5 ∧ r=16)) :
    ∃ D : Net (Fin 5), D.Flexible B C r := by
  rcases (show r%5=0 ∨ r%5=1 ∨ r%5=2 ∨ r%5=3 ∨ r%5=4 by omega) with h|h|h|h|h
  · exact apply_base b15 hc hd (by unfold Above; omega)
  · by_cases h' : 10*B+3 ≤ 3*r
    · exact apply_base b31 hc hd (by unfold Above; omega)
    exact apply_base b26 hc hd (by unfold Above; omega)
  · by_cases h' : 10*B+1 ≤ 3*r
    · exact apply_base b27 hc hd (by unfold Above; omega)
    by_cases h₇ : B=7
    · subst B
      have hr : r=22 := by omega
      subst r
      exact Short.small_7b (by omega)
    exact apply_base b32 hc hd (by unfold Above; omega)
  · exact apply_base b23 hc hd (by unfold Above; omega)
  · by_cases h' : 10*B+2 ≤ 3*r
    · exact apply_base b34 hc hd (by unfold Above; omega)
    exact apply_base b19 hc hd (by unfold Above; omega)

end Five

end RankCompetition.TR05.Jet.Terminal
