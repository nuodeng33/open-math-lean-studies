module

public import RankCompetition.TR05.JetTerminalFlexSixUpper
public import RankCompetition.TR05.JetTerminalFlexCosts
public import RankCompetition.TR05.JetTerminalNetStrip

/-!
Six coefficient rows with a gap at least six. The construction gives the
requested rank itself outside the two indicated small formats.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Six

variable {A B C r n j w s m k u l x y a b g : ℕ}

theorem network (hb : 6 ≤ B) (hc : B+6 ≤ C) (hl : 3*B+1 ≤ r)
    (hd : r*(B+C+4) ≤ 6*B*C) (hlt : C < r) (he : ¬ (B=6 ∧ (C=23 ∨ C=24))) :
    ∃ D : Net (Fin 6), D.Flexible B C r := by
  by_cases hs : 24*B ≤ 5*r+12
  · have hh : r*(6+B+C-2) ≤ 6*B*C := by
      rw [show 6+B+C-2=B+C+4 by omega]
      exact hd
    have ht : (6-1)*(6*B-r) ≤ 6*(6+B-4) := by omega
    obtain ⟨D,hD⟩ := Net.strip (by decide : 4≤6) hb (by omega : B ≤ C) hlt hh ht
    exact ⟨D,hD.flexible⟩
  have hu : r+5 ≤ 5*B := by
    by_contra! h
    have h' : 5*B ≤ r+4 := by omega
    nlinarith only [hd,Nat.mul_le_mul_right C h',
      Nat.mul_lt_mul_of_pos_right hlt (by omega : 0 < B+4)]
  have Q : Band B C r := ⟨hb,hc,hl,by omega,hu,hd⟩
  rcases (show r%6=0 ∨ r%6=1 ∨ r%6=2 ∨ r%6=3 ∨ r%6=4 ∨ r%6=5 by omega) with h|h|h|h|h|h
  · exact residue_zero Q h
  · exact residue_one Q h hlt he
  · exact residue_two Q h
  · exact residue_three Q h
  · exact residue_four Q h
  · exact residue_five Q h

end Six

theorem six_exact {B C r : ℕ} (hb : 6 ≤ B) (hc : B+6 ≤ C)
    (hr : r=6*B*C/(B+C+4)) (hlt : C < r) (he : ¬ (B=6 ∧ (C=23 ∨ C=24))) :
    ∃ D : Net (Fin 6), D.Flexible B C r := by
  apply Six.network hb hc _ _ hlt he
  · rw [hr]
    apply (Nat.le_div_iff_mul_le (by omega : 0 < B+C+4)).mpr
    have ht : 3*B-1+1=3*B := by omega
    nlinarith only [hb,Nat.mul_le_mul_left (3*B-1) hc,
      congrArg (·*C) ht,congrArg (·*(B+6)) ht]
  · rw [hr]
    exact Nat.div_mul_le_self _ _

theorem six {B C r : ℕ} (hb : 6 ≤ B) (hc : B+6 ≤ C)
    (hr : r=6*B*C/(B+C+4)) (hlt : C < r) (he : ¬ (B=6 ∧ (C=23 ∨ C=24))) :
    ∃ m, r ≤ m ∧ ∃ D : Net (Fin 6), D.Flexible B C m :=
  ⟨r,le_rfl,six_exact hb hc hr hlt he⟩

end RankCompetition.TR05.Jet.Terminal
