module

public import LogRank.PledgeCorrect
public import LogRank.PledgeUnion

/-! Even if each local certificate has its own label and its own
exception positions, the same list and the same basis suffice. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Pledge

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid Latch Glide Literals Oracle
variable {X Y I J : Type} {f : X → Y → Bool} {a d h k m n r s t u R : ℕ}
variable {l : Fin r ↪ X} {C : I → Y → Bool} {g : Y → Bool} {D : Finset (Finset Y)}
variable {i : Fin r} {j z : J}

variable [Fintype Y]

def Can (f : X → Y → Bool) (l : Fin r ↪ X) (C : I → Y → Bool) (m k : ℕ)
    (g : Y → Bool) :=
  Covered f l C k (Oracle.price r m k) g ∨ Individual f l C k (allowance r m k) g

def targets (f : X → Y → Bool) (l : Fin r ↪ X) (C : I → Y → Bool) (m k : ℕ) :=
  univ.filter fun g => affine f g ∧ Can f l C m k g

def rows [Fintype X] (f : X → Y → Bool) (l : Fin r ↪ X) (C : I → Y → Bool) (m k : ℕ) :=
  univ.filter fun x => Can f l C m k (f x)

variable [Fintype X] [Fintype I]

theorem estimate (hc : Stable f 1 a) (ha : 0 < a) (hr : 64 ≤ (bitMatrix f).rank)
    (hs : ∀ g, affine f g → Can f l C m k g → g ∈ candidates f C ∨ ReadsOne f l g) :
    (targets f l C m k).card ≤ Fintype.card I+2*r ∧
      (rows f l C m k).card * (bitMatrix f).rank^a ≤ (Fintype.card I+2*r)*Fintype.card X := by
  have hh : targets f l C m k ⊆ candidates f C ∪ poles f l := by
    intro g hg
    obtain ⟨hg₁,hg₂⟩ := (mem_filter.mp hg).2
    exact mem_union.mpr ((hs g hg₁ hg₂).imp_right found)
  have hv := ((card_le_card hh).trans (card_union_le ..)).trans
    (Nat.add_le_add (list_bound hc ha hr C) (pole_count f l))
  refine ⟨hv,(listed hc _ _ ?_).trans (Nat.mul_le_mul_right _ hv)⟩
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,Glide.row f x,(mem_filter.mp hx).2⟩

theorem select (hc : Stable f 1 (exponent h m k))
    (hr : 64 ≤ (bitMatrix f).rank) (hr' : (bitMatrix f).rank < 2^h)
    (ht : 4*k+1 ≤ (bitMatrix f).rank) (hi : Fintype.card I ≤ (bitMatrix f).rank^m)
    (C : I → Y → Bool) :
    let r := (bitMatrix f).rank
    ∃ l : Fin r ↪ X, LinearIndependent ℝ ((bitMatrix f).row ∘ l) ∧
      ∀ g, affine f g → Can f l C m k g →
        (g ∈ candidates f C ∨ ReadsOne f l g) := by
  let r := (bitMatrix f).rank
  have he := few (by omega : 2 ≤ (bitMatrix f).rank) hi C
  obtain ⟨l,hl,hs⟩ := Latch.basis hc hr hr' ht (exponent_eq h m k).ge he
    (fun _ hx => (mem_filter.mp hx).2)
  rw [← price_eq] at hs
  refine ⟨l,hl,?_⟩
  intro g hg h₀
  have hb := Pledge.mass (by omega : 2 ≤ (bitMatrix f).rank) hi C
  have hn : r^3 ≤ Oracle.price r m k :=
    Nat.pow_le_pow_right (by unfold r;omega) (by omega : 3 ≤ 2*m+8*k+8)
  have hh : 0 < h := Nat.pos_of_ne_zero fun hz => by rw [hz,pow_zero] at hr';omega
  apply Pledge.restrict hc (by unfold exponent;positivity) hr hs ht rfl hb hn hg
  exact h₀.elim id (independent hr (by omega))

end LogRank.Pledge
