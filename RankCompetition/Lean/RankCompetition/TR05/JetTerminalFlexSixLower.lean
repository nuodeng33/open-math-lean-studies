module

public import RankCompetition.TR05.JetTerminalFlexSixShort

/-!
Linear inequalities separate the enlargement cones at residues zero and one.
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

structure Band (B C r : ℕ) : Prop where
  small : 6 ≤ B
  width : B+6 ≤ C
  lower : 3*B+1 ≤ r
  upper : 5*r+12 < 24*B
  rank : r+5 ≤ 5*B
  dim : r*(B+C+4) ≤ 6*B*C

theorem residue_zero (Q : Band B C r) (h : r%6=0) :
    ∃ D : Net (Fin 6), D.Flexible B C r := by
  obtain ⟨hb,hc,hl,hu,hm,hd⟩ := Q
  by_cases h₂ : 3*r+6 ≤ 12*B
  · exact apply_base base1_18 hc hd (by unfold Above; omega)
  by_cases h₃ : 4*r+12 ≤ 18*B
  · exact apply_base base2_24 hc hd (by unfold Above; omega)
  exact apply_base base3_30 hc hd (by unfold Above; omega)

theorem one_low (Q : Band B C r) (h : r%6=1) (hp : 3*r+9 ≤ 12*B) :
    ∃ D : Net (Fin 6), D.Flexible B C r := by
  obtain ⟨hb,hc,hl,hu,hm,hd⟩ := Q
  by_cases h₁ : r=3*B+1
  · by_cases h₁₀ : 10 ≤ B
    · exact apply_base base1_31 hc hd (by unfold Above; omega)
    rcases (show (B=6 ∧ r=19) ∨ (B=8 ∧ r=25) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact short6_19 (by omega)
    · exact short8_25 (by omega)
  by_cases h₂ : 3*r+21 ≤ 12*B
  · exact apply_base base1_37 hc hd (by unfold Above; omega)
  by_cases h₃ : 3*r+15 ≤ 12*B
  · by_cases h₄ : 3*B+10 ≤ r
    · exact apply_base base1_55 hc hd (by unfold Above; omega)
    rcases (show (B=9 ∧ r=31) ∨ (B=12 ∧ r=43) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact short9_31 (by omega)
    · exact short12_43 (by omega)
  by_cases h₄ : 3*B+19 ≤ r
  · exact apply_base base1_85 hc hd (by unfold Above; omega)
  rcases (show (B=7 ∧ r=25) ∨ (B=10 ∧ r=37) ∨ (B=13 ∧ r=49) ∨
      (B=16 ∧ r=61) ∨ (B=19 ∧ r=73) by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact short7_25 (by omega)
  · exact short10_37 (by omega)
  · exact short13_49 (by omega)
  · exact short16_61 (by omega)
  · exact short19_73 (by omega)

theorem residue_one (Q : Band B C r) (h : r%6=1)
    (hr : C<r) (he : ¬ (B=6 ∧ (C=23 ∨ C=24))) :
    ∃ D : Net (Fin 6), D.Flexible B C r := by
  by_cases hp : 3*r+9 ≤ 12*B
  · exact one_low Q h hp
  obtain ⟨hb,hc,hl,hu,hm,hd⟩ := Q
  by_cases h₂ : 3*r+3 = 12*B
  · by_cases h₁₁ : 11 ≤ B
    · exact apply_base base2_43 hc hd (by unfold Above; omega)
    obtain ⟨rfl,rfl⟩ : B=8 ∧ r=31 := by omega
    exact short8_31 (by omega)
  by_cases h₃ : 4*r+14 ≤ 18*B
  · exact apply_base base2_37 hc hd (by unfold Above; omega)
  by_cases h₄ : 4*r+8 = 18*B
  · by_cases h₁₀ : 10 ≤ B
    · exact apply_base base3_43 hc hd (by unfold Above; omega)
    obtain ⟨rfl,rfl⟩ : B=6 ∧ r=25 := by omega
    omega
  by_cases h₅ : 5*r+19 ≤ 24*B
  · exact apply_base base3_49 hc hd (by unfold Above; omega)
  exact apply_base base4_31 hc hd (by unfold Above; omega)

end Six

end RankCompetition.TR05.Jet.Terminal
