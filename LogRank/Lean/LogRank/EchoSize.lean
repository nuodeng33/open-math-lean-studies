module

public import LogRank.EchoCylinder

/-! Count actual row types even on a table with repeated indices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Echo

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}


variable [Fintype X] [Fintype Y]

theorem distinct (hc : Stable f d a) :
    (bitMatrix f).rank ^ a ≤ Fintype.card (Set.range f) := by
  let _ := hc.left
  let _ := hc.right
  let p : X → Set.range f := Set.rangeFactorization f
  let B (w : Set.range f) := univ.filter fun x => p x = w
  have hh (w : Set.range f) : (B w).card * (bitMatrix f).rank ^ a ≤ Fintype.card X := by
    have he (x) (hx : x ∈ B w) (y) (_ : y ∈ (univ : Finset Y)) : f x y = w.val y :=
      congrFun (congrArg (fun j : Set.range f => j.val) (mem_filter.mp hx).2) y
    have h := (hc.rank (B w) univ).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (patch f _ _ w.val he) _))
    rw [card_univ,one_pow,mul_one,Nat.mul_right_comm] at h
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right _ _) _)).trans
      (Nat.le_of_mul_le_mul_right h Fintype.card_pos)
  have ha : ∑ w, (B w).card = Fintype.card X :=
    (card_eq_sum_card_fiberwise (s := univ) (f := p) (t := univ)
      (fun _ _ => mem_univ _)).symm.trans card_univ
  have h := sum_le_sum (s:=univ) fun w _ => hh w
  rw [← sum_mul,ha,sum_const,card_univ,smul_eq_mul,mul_comm (Fintype.card X)] at h
  exact Nat.le_of_mul_le_mul_right h Fintype.card_pos

theorem stable_size (hc : Stable f d a) (hr : 2 ≤ (bitMatrix f).rank) :
    a ≤ (bitMatrix f).rank := by
  have h := (Nat.pow_le_pow_left hr a).trans ((distinct hc).trans (row_card f))
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

end LogRank.Echo
