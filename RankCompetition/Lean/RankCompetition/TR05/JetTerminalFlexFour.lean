module

public import RankCompetition.TR05.JetTerminalFlexFourTop
public import RankCompetition.TR05.JetTerminalFlexCosts
public import RankCompetition.TR05.JetTerminalNetStrip

/-!
Four rows with C at least B+3. One primary per row suffices below the
transition. At and above it the two-primary construction applies.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Four

variable {B C r n k u p q m t d e l : ℕ}

theorem network (hb : 4 ≤ B) (hc : B+3 ≤ C) (hr : 2*B ≤ r)
    (hd : r*(B+C+2) ≤ 4*B*C) (hlt : C < r) (he : ¬ (B=4 ∧ C=8)) :
    ∃ D : Net (Fin 4), D.Flexible B C r := by
  rcases lt_or_ge (3*r) (8*B-4) with h|h
  · exact one hb hc he hd hr h
  rcases lt_or_ge (3*r) (8*B) with h'|h'
  · exact two hb hlt hd h h' (by omega)
  have hh : r*(4+B+C-2) ≤ 4*B*C := by
    rw [show 4+B+C-2=B+C+2 by omega]
    exact hd
  have hs : (4-1)*(4*B-r) ≤ 4*(4+B-4) := by omega
  obtain ⟨D,hD⟩ := Net.strip le_rfl hb (by omega : B ≤ C) hlt hh hs
  exact ⟨D,hD.flexible⟩

theorem floor_bounds (hc : B+3 ≤ C) (hr : r=4*B*C/(B+C+2)) :
    2*B ≤ r ∧ r*(B+C+2) ≤ 4*B*C := by
  rw [hr]
  refine ⟨(Nat.le_div_iff_mul_le (by omega : 0<B+C+2)).mpr ?_,
    Nat.div_mul_le_self _ _⟩
  have := Nat.mul_le_mul_left (2*B) (by omega : B+C+2 ≤ 2*C)
  nlinarith only [this]

end Four

theorem four_exact {B C r : ℕ} (hb : 4 ≤ B) (hc : B+3 ≤ C)
    (hr : r=4*B*C/(B+C+2)) (hlt : C < r) (he : ¬ (B=4 ∧ C=8)) :
    ∃ D : Net (Fin 4), D.Flexible B C r := by
  obtain ⟨hl,hd⟩ := Four.floor_bounds hc hr
  exact Four.network hb hc hl hd hlt he

theorem four {B C r : ℕ} (hb : 4 ≤ B) (hc : B+3 ≤ C)
    (hr : r=4*B*C/(B+C+2)) (hlt : C < r) (he : ¬ (B=4 ∧ C=8)) :
    ∃ m, r ≤ m ∧ ∃ D : Net (Fin 4), D.Flexible B C m :=
  ⟨r,le_rfl,four_exact hb hc hr hlt he⟩

end RankCompetition.TR05.Jet.Terminal
