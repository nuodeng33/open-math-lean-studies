module

public import RankCompetition.TR05.JetTriangleLarge

/-!
An eight-bit offset at each row. The checker only needs to examine consecutive rows.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Triangle

variable {a b c h r q s x y u v m t z w k : ℕ}
open Twin.Check Duo
def ahead (c i : ℕ) : ℕ := if i+1 < c then i+1 else 0
def weight (k i : ℕ) := (k >>> (8*i)) % 256
def pick (c s i : ℕ) := if (i*(c-s))%c<s then 1 else 0

def rowOK (a b c q r s k i : ℕ) : Bool :=
  let j := ahead c i
  let u := q+pick c s j
  let v := q+pick c s (ahead c j)
  let l := weight k i
  let l' := weight k j
  decide (l+2 ≤ q) && (decide (l+1+u+v ≤ b) || decide (l+u+v ≤ l'+a)) &&
    decide (r+((u-1)^2+1)+l^2 ≤ (a-v)*(b-v)+v+(l')^2)

def runs (a b c q r s k : ℕ) := decide (3 ≤ q) && each (rowOK a b c q r s k) c

variable (D : Sizes a b c q r x y s)
include D

theorem Sizes.picks (i : Fin c) : bit r i = pick c s i := by
  have h := D.pos
  have hs := D.rem
  have hx : r%c=s := by
    rw [D.sum,Nat.mul_add_mod,Nat.mod_eq_of_lt hs]
  unfold bit residue pick
  rw [hx]

theorem Sizes.ahead (i : Fin c) : (turn D.pos i).val = Triangle.ahead c i := by
  have := Circuit.EqualRows.rotate_cases (show 1<c by have := D.pos;omega) i
  change (turn D.pos i).val = _ ∨ (turn D.pos i).val+c = _ at this
  unfold Triangle.ahead
  have := (turn D.pos i).isLt
  split <;> omega

theorem Sizes.run (h : runs a b c q r s k = true) : Allocated a b c r := by
  obtain ⟨hq,h'⟩ := Bool.and_eq_true_iff.mp h
  have hi (i : Fin c) := all h' i i.isLt
  simp only [rowOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hi
  refine D.pack (of_decide_eq_true hq) (fun i => weight k i) (fun i => (hi i).1.1) ?_
  intro i
  simp only [D.picks,D.ahead]
  exact ⟨(hi i).2,(hi i).1.2⟩

end RankCompetition.TR05.Jet.Triangle
