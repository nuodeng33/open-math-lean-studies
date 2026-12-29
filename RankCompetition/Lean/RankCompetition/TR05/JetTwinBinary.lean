module

public import RankCompetition.TR05.JetCircuitRoutes
public import Mathlib.Tactic.Linarith

/-!
The two exceptional binary prefixes fit the earlier transposed test.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Twin

open Circuit Circuit.EqualRows
variable {a b c p q s r m n t : ℕ}

theorem tiny (hb : 2048 ≤ b) (hs : 1 ≤ s) (hs' : s ≤ 2)
    (hr : r*(b+b+s) ≤ 2^s*(b*b*2)) :
    r + ((r-1)/b+1)*(b+s-1) ≤ 2^s*(b*2) := by
  have hp : 0 < b := by omega
  rcases (show s=1 ∨ s=2 by omega) with h|h
  · subst s
    have h₁ : r ≤ 2*b := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0<b+b+1)
      nlinarith
    have h₂ : (r-1)/b < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    rw [Nat.add_sub_cancel]
    have h₃ := Nat.mul_le_mul_right b (by omega : (r-1)/b+1 ≤ 2)
    omega
  subst s
  have h₁ : r+4 ≤ 4*b := by
    by_contra! h'
    have ht := Nat.mul_le_mul_right (b+b+2) (show 4*b ≤ r+3 by omega)
    nlinarith
  have h₂ : (r-1)/b < 4 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  have h₃ := Nat.mul_le_mul_right (b+2-1) (by omega : (r-1)/b+1 ≤ 4)
  omega

end RankCompetition.TR05.Jet.Twin
