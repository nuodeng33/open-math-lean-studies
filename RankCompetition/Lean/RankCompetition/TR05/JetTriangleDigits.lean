module

public import RankCompetition.TR05.JetTriangleSize
public import RankCompetition.TR05.JetDuoOrbit

/-!
Bound each adjacent pair of sizes and each length-three and length-four interval of the cyclic word.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Triangle

variable {a b c h r q s x y u v m t z w k : ℕ}
open Duo
variable (D : Sizes a b c q r x y s)

def bit (r : ℕ) (i : Fin c) := if residue r i < r%c then 1 else 0

theorem small (i : Fin c) : bit r i ≤ 1 := by unfold bit;split <;> omega

include D

theorem Sizes.lo : q*c ≤ r := by rw [D.sum,mul_comm];omega
theorem Sizes.hi : r < (q+1)*c := by rw [D.sum,Nat.succ_mul,mul_comm q];have := D.rem;omega

theorem Sizes.spread : 2*r ≤ a*c := by
  have hc := D.pos
  have hx := D.width
  have ha := D.lt
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < b)
  nlinarith only [D.budget,Nat.mul_le_mul_left r (show 2*b ≤ a+b+c-2 by omega)]

theorem Sizes.two : x=0 → s=0 := by
  have h := D.spread
  rw [D.sum,D.first] at h
  intro hx
  rw [hx] at h
  nlinarith only [h]

theorem Sizes.rotate (i : Fin c) :
    c*bit r i + residue r i = s + residue r (turn D.pos i) := by
  have h := Duo.step D.pos D.lo D.hi i
  change c*(q+bit r i) + _ = _ at h
  have := D.sum
  rw [mul_add] at h
  omega

theorem Sizes.pair (i : Fin c) :
    bit r i + bit r (turn D.pos i) ≤ x := by
  have ha := D.pos
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<c)
  have h₁ := D.rotate i
  have h₂ := D.rotate (turn D.pos i)
  have h₃ : residue r (turn D.pos (turn D.pos i)) < c := Nat.mod_lt _ (by omega)
  have h₄ : 2*s ≤ c*x := by
    have h := D.spread
    rw [D.first,D.sum] at h
    nlinarith only [h]
  by_contra! h
  have h₅ := Nat.mul_le_mul_left c (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left h))
  rw [Nat.mul_succ,mul_add] at h₅
  omega

theorem Sizes.digits (h₁ : 4*s ≤ w*c) (h₂ : 3*s ≤ h*c) (i : Fin c) :
    let f := turn D.pos
    let k := f.symm i
    bit r k + bit r i + bit r (f i) + bit r (f (f i)) ≤ w ∧
    bit r i + bit r (f i) + bit r (f (f i)) ≤ h := by
  intro f k
  have ha := D.pos
  have h₃ := D.rotate k
  have h₄ := D.rotate i
  have h₅ := D.rotate (f i)
  have h₆ := D.rotate (f (f i))
  have h₇ : residue r (f (f (f i))) < c := Nat.mod_lt _ (by omega)
  have h₈ : turn D.pos k = i := f.apply_symm_apply _
  rw [h₈] at h₃
  change _ = s + residue r (f i) at h₄
  change _ = s + residue r (f (f i)) at h₅
  change _ = s + residue r (f (f (f i))) at h₆
  constructor
  · by_contra! hx
    have he := Nat.mul_le_mul_left c hx
    rw [Nat.mul_succ,mul_add,mul_add,mul_add,mul_comm c w] at he
    omega
  by_contra! hx
  have he := Nat.mul_le_mul_left c hx
  rw [Nat.mul_succ,mul_add,mul_add,mul_comm c h] at he
  omega

end RankCompetition.TR05.Jet.Triangle
