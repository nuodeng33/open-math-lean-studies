module

public import LogRank.FibreRelative

/-! One color class projects onto at least seven eighths of the alphabet on all but a bounded number of coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slice

open Finset Matrix Module Switchboard Axis Fibre LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}

variable (C : (Fin q → X) → J) [Fintype X]

def footprint (c : J) (i : Fin q) := univ.filter (Projects C i c)

def lost (c : J) := univ.filter fun i => 8*(footprint C c i).card < 7*Fintype.card X

def inFactor (c : J) (i : Fin q) := if i ∈ lost C c then (8:ℕ) else 1
def outFactor (c : J) (i : Fin q) := if i ∈ lost C c then (7:ℕ) else 1

theorem expense_at (c : J) (i : Fin q) :
    inFactor C c i * (footprint C c i).card ≤ outFactor C c i * Fintype.card X := by
  unfold inFactor outFactor
  split_ifs with h
  · exact (mem_filter.mp h).2.le
  simp only [one_mul]
  exact card_le_univ _

theorem pricing (c : J) :
    8^(lost C c).card * (univ.filter fun p => C p = c).card ≤
    7^(lost C c).card * (Fintype.card X)^q := by
  have hh : (univ.filter fun p => C p = c).card ≤ ∏ i, (footprint C c i).card := by
    let V := univ.filter fun p => C p = c
    let f (p : V) (i) : footprint C c i :=
      ⟨p.val i,mem_filter.mpr ⟨mem_univ _,p.val,rfl,(mem_filter.mp p.property).2⟩⟩
    have hi : Function.Injective f := fun _ _ he =>
      Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i))
    simpa only [Fintype.card_coe,Fintype.card_pi] using Fintype.card_le_of_injective f hi
  have hs := Finset.prod_le_prod (s := univ) (fun i _ => expense_at C c i)
  rw [prod_mul_distrib,prod_mul_distrib] at hs
  have he (v : ℕ) : ∏ i, (if i ∈ lost C c then v else 1) = v^(lost C c).card := by
    rw [← prod_filter,show univ.filter (fun i => i ∈ lost C c) = lost C c by ext;simp,
      prod_const]
  unfold inFactor outFactor at hs
  rw [he,he,prod_const,card_univ,Fintype.card_fin] at hs
  exact (Nat.mul_le_mul_left _ hh).trans hs

end LogRank.Slice
