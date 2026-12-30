module

public import LogRank.OracleMenu

/-! Any predetermined list has small total weight in the actual rows,
including all repeated indices. Count the virtual targets separately. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oracle

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid Latch Glide Literals
variable {X Y I J : Type} {f : X → Y → Bool} {a b d h k m n r s t u R : ℕ}
variable {l : Fin r ↪ X} {P : (Fin r → Bool) → I} {C : I → Y → Bool}
variable {g : Y → Bool} {D : Finset (Finset Y)}

variable [Fintype X] [Fintype Y]

theorem atom (hc : Stable f d a) (g : Y → Bool) :
    (univ.filter fun x => f x = g).card * (bitMatrix f).rank ^ a ≤ Fintype.card X := by
  let _ := hc.right
  let B := univ.filter fun x => f x = g
  have he (x) (hx : x ∈ B) (y) (_ : y ∈ (univ : Finset Y)) : f x y = g y :=
    congrFun (mem_filter.mp hx).2 y
  have h := (hc.rank B univ).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Echo.patch f _ _ g he) _))
  rw [card_univ,one_pow,mul_one,Nat.mul_right_comm] at h
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right _ _) _)).trans
    (Nat.le_of_mul_le_mul_right h Fintype.card_pos)

theorem listed (hc : Stable f d a) (S : Finset X) (L : Finset (Y → Bool))
    (hl : ∀ x ∈ S, f x ∈ L) :
    S.card*(bitMatrix f).rank^a ≤ L.card*Fintype.card X := by
  let F := fun g => univ.filter fun x => f x = g
  have h : S ⊆ L.biUnion F := fun x hx => mem_biUnion.mpr
    ⟨f x,hl x hx,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  apply (Nat.mul_le_mul_right _ ((card_le_card h).trans card_biUnion_le)).trans
  rw [sum_mul]
  apply (sum_le_sum fun g _ => atom hc g).trans
  rw [sum_const,smul_eq_mul]

def reached (f : X → Y → Bool) (l : Fin r ↪ X) (C : I → Y → Bool) (m k : ℕ) :=
  univ.filter fun x => Solves f l C m k (f x)

def virtual (f : X → Y → Bool) (l : Fin r ↪ X) (C : I → Y → Bool) (m k : ℕ) :=
  univ.filter fun g => affine f g ∧ Solves f l C m k g

theorem volume [Fintype I] (hc : Stable f 1 a) (ha : 0 < a) (hr : 64 ≤ (bitMatrix f).rank)
    (hs : ∀ g, affine f g → Solves f l C m k g → g ∈ candidates f C ∨ ReadsOne f l g) :
    (virtual f l C m k).card ≤ Fintype.card I+2*r ∧
      (reached f l C m k).card * (bitMatrix f).rank^a ≤ (Fintype.card I+2*r)*Fintype.card X := by
  have hh : virtual f l C m k ⊆ candidates f C ∪ poles f l := by
    intro g hg
    obtain ⟨hg₁,hg₂⟩ := (mem_filter.mp hg).2
    exact mem_union.mpr ((hs g hg₁ hg₂).imp_right found)
  have hv := ((card_le_card hh).trans (card_union_le ..)).trans
    (Nat.add_le_add (list_bound hc ha hr C) (pole_count f l))
  refine ⟨hv,(listed hc _ _ ?_).trans (Nat.mul_le_mul_right _ hv)⟩
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,Glide.row f x,(mem_filter.mp hx).2⟩

end LogRank.Oracle
