import KSFinalCcSlice

namespace KSFinal
noncomputable section
namespace CellCost
open Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

theorem same_layer (e j : ℕ) (x : Letter) (hj : j<2^e) :
    measure e j (atom x)=prior (atom x) e j+diff (atom x) e j := by
  rw [measure_atom]
  cases x with
  | half =>
    cases e <;> simp only [prior,measure_atom,charge] <;> simp [diff,atom]
  | node b r z =>
    rcases lt_trichotomy r e with h|h|h
    · cases e with
      | zero => omega
      | succ e =>
        rw [prior,measure_atom]
        have he : r≤e := by omega
        simp [charge,diff,atom,h.ne.symm,he,h.le,Nat.mod_mod_of_dvd j (pow_dvd_pow 2 he)]
    · subst r
      have hp : prior (atom (node b e z)) e j=0 := by
        cases e <;> simp [prior,measure_atom,charge]
      rw [hp,zero_add]
      simp only [charge,Nat.mod_eq_of_lt hj]
      cases b <;> by_cases h : j=z <;>
        simp [diff,atom,h,Ne.symm,multiplier]
    have hp : prior (atom (node b r z)) e j=0 := by
      cases e with
      | zero => rfl
      | succ e => simp [prior,measure_atom,charge,show ¬r≤e by omega]
    rw [hp,zero_add]
    simp [charge,diff,atom,h.ne,not_le.mpr h]

theorem step (S : Word) (e j : ℕ) (hj : j<2^e) :
    measure e j S=prior S e j+diff S e j := by
  induction S using Multiset.induction_on with
  | empty => simp [prior_empty,diff]
  | @cons x S ih =>
    change measure e j (atom x+S) = prior (atom x+S) e j + diff (atom x+S) e j
    rw [map_add,prior_add,diff_add,same_layer _ _ _ hj,ih,add_add_add_comm]

def birth (S : Word) (e j : ℕ) :=
  |measure e j S|+|diff S e j|-|prior S e j|

theorem growth (S : Word) (e j : ℕ) (hj : j<2^e) :
    0≤birth S e j ∧ 2*|measure e j S|≤2*|prior S e j|+birth S e j := by
  rw [birth,step _ _ _ hj]
  simp only [abs_eq_max_neg]
  omega

end CellCost
end
end KSFinal
