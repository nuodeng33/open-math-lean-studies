module

public import RankCompetition.TR05.JetTerminalFlexSixLower

/-!
The remaining four residues use only a few isolated small pairs.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Six

variable {A B C r n j w s m k u l x y a b g : ℕ}

open Base

theorem residue_two (Q : Band B C r) (h : r%6=2) :
    ∃ D : Net (Fin 6), D.Flexible B C r := by
  obtain ⟨hb,hc,hl,hu,hm,hd⟩ := Q
  by_cases h₁ : r=3*B+2
  · by_cases h₁₂ : 12 ≤ B
    · exact apply_base base1_38 hc hd (by unfold Above; omega)
    rcases (show (B=6 ∧ r=20) ∨ (B=8 ∧ r=26) ∨ (B=10 ∧ r=32) by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact short6_20 (by omega)
    · exact short8_26 (by omega)
    · exact short10_32 (by omega)
  by_cases h₂ : 3*r+6 ≤ 12*B
  · exact apply_base base1_26 hc hd (by unfold Above; omega)
  by_cases h₃ : 4*r+16 ≤ 18*B
  · exact apply_base base2_32 hc hd (by unfold Above; omega)
  by_cases h₄ : 4*r+10 = 18*B
  · by_cases h₁₃ : 13 ≤ B
    · exact apply_base base3_56 hc hd (by unfold Above; omega)
    obtain ⟨rfl,rfl⟩ : B=9 ∧ r=38 := by omega
    exact short9_38 (by omega)
  by_cases h₅ : 5*r+20 ≤ 24*B
  · exact apply_base base3_44 hc hd (by unfold Above; omega)
  exact apply_base base4_26 hc hd (by unfold Above; omega)

theorem residue_three (Q : Band B C r) (h : r%6=3) :
    ∃ D : Net (Fin 6), D.Flexible B C r := by
  obtain ⟨hb,hc,hl,hu,hm,hd⟩ := Q
  by_cases h₁ : 3*r+15 ≤ 12*B
  · exact apply_base base1_27 hc hd (by unfold Above; omega)
  by_cases h₂ : 3*r+9 = 12*B
  · by_cases h₉ : 9 ≤ B
    · exact apply_base base1_33 hc hd (by unfold Above; omega)
    obtain ⟨rfl,rfl⟩ : B=6 ∧ r=21 := by omega
    exact short6_21 (by omega)
  by_cases h₃ : 3*r+3 = 12*B
  · exact apply_base base2_27 hc hd (by unfold Above; omega)
  by_cases h₄ : 4*r+12 ≤ 18*B
  · exact apply_base base2_33 hc hd (by unfold Above; omega)
  by_cases h₅ : 5*r+21 ≤ 24*B
  · exact apply_base base3_39 hc hd (by unfold Above; omega)
  exact apply_base base4_21 hc hd (by unfold Above; omega)

theorem residue_four (Q : Band B C r) (h : r%6=4) :
    ∃ D : Net (Fin 6), D.Flexible B C r := by
  obtain ⟨hb,hc,hl,hu,hm,hd⟩ := Q
  by_cases h₁ : r=3*B+1
  · exact apply_base base1_16 hc hd (by unfold Above; omega)
  by_cases h₂ : 3*r+6 ≤ 12*B
  · exact apply_base base1_22 hc hd (by unfold Above; omega)
  by_cases h₃ : 4*r+14 ≤ 18*B
  · exact apply_base base2_28 hc hd (by unfold Above; omega)
  by_cases h₄ : 5*r+22 ≤ 24*B
  · exact apply_base base3_34 hc hd (by unfold Above; omega)
  exact apply_base base4_16 hc hd (by unfold Above; omega)

theorem residue_five (Q : Band B C r) (h : r%6=5) :
    ∃ D : Net (Fin 6), D.Flexible B C r := by
  obtain ⟨hb,hc,hl,hu,hm,hd⟩ := Q
  by_cases h₂ : 3*r+9 ≤ 12*B
  · exact apply_base base1_17 hc hd (by unfold Above; omega)
  by_cases h₃ : 4*r+16 ≤ 18*B
  · exact apply_base base2_23 hc hd (by unfold Above; omega)
  by_cases h₄ : 4*r+10 = 18*B
  · by_cases h₁₁ : 11 ≤ B
    · exact apply_base base3_47 hc hd (by unfold Above; omega)
    obtain ⟨rfl,rfl⟩ : B=7 ∧ r=29 := by omega
    exact short7_29 (by omega)
  by_cases h₅ : 5*r+23 ≤ 24*B
  · exact apply_base base3_53 hc hd (by unfold Above; omega)
  by_cases h₁₈ : 18 ≤ B
  · exact apply_base base4_83 hc hd (by unfold Above; omega)
  rcases (show (B=8 ∧ r=35) ∨ (B=13 ∧ r=59) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact short8_35 (by omega)
  · exact short13_59 (by omega)

end Six

end RankCompetition.TR05.Jet.Terminal
