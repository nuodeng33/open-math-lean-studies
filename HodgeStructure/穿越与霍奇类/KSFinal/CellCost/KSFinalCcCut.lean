import KSFinalDyHodge

namespace KSFinal
noncomputable section
namespace CellCost
open Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

/-- Internal nodes of the dyadic forest, labelled by level and residue. -/
abbrev Key (a : ℕ) := Σ e : Fin a, Fin (2^e.val)

def gate (i : Key a) (b : Bool) := cell b i.1.val i.2.val

def delta (i : Key a) : Key a → ℕ := fun k => if i=k then 1 else 0

/-- Signed crossing of a single test path, counting a minus letter positively. -/
def charge (e j : ℕ) : Letter → ℤ
  | half => 0
  | node b r z => if r≤e ∧ j%2^r=z then -multiplier b else 0

def flux (k : Key a) : Word →+ ℤ where
  toFun S := (S.map (charge k.1.val k.2.val)).sum
  map_zero' := by simp
  map_add' S T := by simp

theorem read_atom (k : Key a) (x : Letter) :
    flux k (atom x)=charge k.1.val k.2.val x := by
  change ((atom x).map (charge k.1.val k.2.val)).sum=_
  simp [atom]

theorem opp_cost (e j : ℕ) (x : Letter) :
    charge e j (opposite x) = -charge e j x := by
  cases x with
  | half => rfl
  | node b r z =>
    cases b <;> by_cases h : r≤e ∧ j%2^r=z <;> simp [opposite,charge,multiplier,h]

theorem free_charge (k : Key a) (x : Letter) :
    flux k (pair x)=0 := by
  rw [pair,map_add,read_atom,read_atom,opp_cost,add_neg_cancel]

theorem children (j z r : ℕ) (hz : z<2^r) :
    (j%2^(r+1)=z ∨ j%2^(r+1)=z+2^r) ↔ j%2^r=z := by
  have hm := Nat.mod_mod_of_dvd j (pow_dvd_pow 2 (Nat.le_succ r))
  have hn := Nat.mod_lt j (show 0<(2:ℕ)^(r+1) by positivity)
  have hp : 0<(2:ℕ)^r := by positivity
  set w := j%2^(r+1)
  rw [pow_succ] at hn
  by_cases hw : w<2^r
  · rw [Nat.mod_eq_of_lt hw] at hm
    omega
  rw [Nat.mod_eq_sub_mod (le_of_not_gt hw),Nat.mod_eq_of_lt (show w-2^r<2^r by omega)] at hm
  omega

end CellCost
end
end KSFinal
