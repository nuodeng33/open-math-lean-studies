module

public import RankCompetition.TR05.JetDuoDrift
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
A balanced cyclic list, including the last-to-first transition.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Duo

variable {a b c h r q s : ℕ}
open Circuit.EqualRows
variable (hc : 3 ≤ c)

def turn := rotation c 1 ((by decide : 1 < 3).trans_le hc)

def residue (r : ℕ) (i : Fin c) := (i.val * (c - r%c))%c

def load (q r : ℕ) (i : Fin c) :=
  q + if residue r i < r%c then 1 else 0

theorem load_cases (q r : ℕ) (i : Fin c) : load q r i = q ∨ load q r i = q+1 := by
  unfold load
  split <;> simp

theorem distinct (i : Fin c) : turn hc i ≠ i := rotate_ne _ (by decide) _

theorem period (i : Fin c) : turn hc (turn hc i) ≠ i := by
  intro hi
  have h₁ : (turn hc i).val = i.val+1 ∨ (turn hc i).val+c = i.val+1 := rotate_cases _ _
  have h₂ : (turn hc (turn hc i)).val = (turn hc i).val+1 ∨
      (turn hc (turn hc i)).val+c = (turn hc i).val+1 := rotate_cases _ _
  rw [hi] at h₂
  omega

theorem next_value (r : ℕ) (i : Fin c) :
    residue r (turn hc i) = (residue r i + (c-r%c))%c := by
  have h : (turn hc i).val = i.val+1 ∨ (turn hc i).val+c = i.val+1 := rotate_cases _ _
  have he : ((turn hc i).val * (c-r%c))%c = ((i.val+1)*(c-r%c))%c := by
    rcases h with h|h
    · rw [h]
    rw [← h,add_mul,Nat.add_mul_mod_self_left]
  rw [residue,he,Nat.succ_mul,residue,Nat.mod_add_mod]

theorem step (h₁ : q*c ≤ r) (h₂ : r < (q+1)*c) (i : Fin c) :
    c*load q r i + residue r i = r+residue r (turn hc i) := by
  have hq : q = r/c := by
    apply le_antisymm ((Nat.le_div_iff_mul_le (by omega : 0 < c)).mpr h₁)
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < c)).mpr h₂)
  have ht := Nat.mod_add_div r c
  rw [← hq] at ht
  have hx : residue r i < c := Nat.mod_lt _ (by omega)
  have hu := Nat.mod_lt r (by omega : 0<c)
  rw [next_value,load,mul_add]
  split
  · rw [Nat.mod_eq_of_lt (by omega : residue r i+(c-r%c)<c),mul_one]
    omega
  rw [Nat.mod_eq_sub_mod (by omega : c ≤ residue r i+(c-r%c)),
    Nat.mod_eq_of_lt (by omega : residue r i+(c-r%c)-c<c),mul_zero]
  omega

include hc in
theorem load_sum (h₁ : q*c ≤ r) (h₂ : r < (q+1)*c) : (∑ i : Fin c, load q r i) = r := by
  have he := sum_congr (s₁:=univ) rfl (fun i _ => step hc h₁ h₂ i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    show c • r = c * r by simp,Equiv.sum_comp (turn hc) (residue r)] at he
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < c) (Nat.add_right_cancel he)

end RankCompetition.TR05.Jet.Duo
