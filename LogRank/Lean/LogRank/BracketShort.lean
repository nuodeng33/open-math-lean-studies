module

public import LogRank.BracketInner

/-! Count rows that fail to split a given column set by the
prescribed factor. Repeated rows have their original weight. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bracket

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
open Echo
variable {W W' : Submodule ℝ (Y → ℝ)} {S P : Finset Y} {v w : Y → ℝ}


variable [Fintype X] [Fintype Y]

def children (g : Y → Bool) (b : Bool) (A : Finset Y) :=
  A.filter fun y => g y = b

def rate (r : ℕ) := 2*(r+1)

def short (f : X → Y → Bool) (r : ℕ) (A : Finset Y) (w : Bool) :=
  univ.filter fun i => rate r * (children (f i) w A).card < A.card

theorem sparse (hc : Stable f d a) (hr : (bitMatrix f).rank ≤ r)
    (A : Finset Y) (hA : Fintype.card Y ≤ s*A.card) (w : Bool) :
    (short f r A w).card * (bitMatrix f).rank ^ a ≤ 2*s*Fintype.card X := by
  obtain ⟨B,hb,he⟩ := Asym.clean (show (commMatrix f).rank ≤ r from hr) A (!w)
  have hx : short f r A w ⊆ Abundant.bad f A (2*(r+1)) (!w) := by
    intro i hi
    have hw : Abundant.missed f A (!w) i = (children (f i) w A).card := by
      unfold Abundant.missed children
      congr 1
      ext j
      cases h : f i j <;> cases w <;> simp [h]
    exact mem_filter.mpr ⟨mem_univ _,by rw [hw]; exact (mem_filter.mp hi).2⟩
  let _ := hc.right
  have hu : Fintype.card Y ≤ 2*s*B.card :=
    hA.trans ((Nat.mul_le_mul_left s hb).trans_eq (by ring))
  have hn : 0 < B.card := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hu)
  have hd := patch f (short f r A w) B (fun _ => !w) (fun i hi => he i (hx hi))
  have hh := (hc.rank _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd a))
  rw [one_pow,mul_one] at hh
  apply Nat.le_of_mul_le_mul_right _ hn
  rw [mul_right_comm _ (_^a) _,mul_comm (2*s),mul_assoc (Fintype.card X)]
  exact ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right _ _) _)).trans hh).trans
    (Nat.mul_le_mul_left _ hu)

end LogRank.Bracket
