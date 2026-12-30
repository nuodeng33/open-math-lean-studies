import KSFinalCcMonotone

namespace KSFinal
noncomputable section
namespace CellCost
open Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

/-- Extend the path measurement through the last level. -/
def measure (e j : ℕ) : Word →+ ℤ where
  toFun S := (S.map (charge e j)).sum
  map_zero' := by simp
  map_add' S T := by simp

theorem flux_eq (k : Key a) (S : Word) :
    flux k S = measure k.1.val k.2.val S := rfl

theorem measure_atom (e j : ℕ) (x : Letter) :
    measure e j (atom x)=charge e j x := by
  change ((atom x).map (charge e j)).sum=_
  simp [atom]

theorem measure_pair (e j : ℕ) (x : Letter) : measure e j (pair x)=0 := by
  rw [pair,map_add,measure_atom,measure_atom,opp_cost,add_neg_cancel]

theorem leaf {S : Word} (h : Makes a S) {j : ℕ} (hj : j<2^a) : measure a j S=0 := by
  induction h with
  | nil => exact map_zero _
  | duo x => exact measure_pair _ _ x
  | four b hr z hz =>
    rw [cell,split,map_add,map_add,map_add,measure_atom,measure_atom,measure_atom,measure_atom,
      parent_cost _ _ _ _ hj hz,ite_eq_right (by omega)]
  | add _ _ h1 h2 => rw [map_add,h1,h2,zero_add]
  | cancel x _ h => rwa [map_add,measure_pair,add_zero] at h

def prior (S : Word) : ℕ → ℕ → ℤ
  | 0,_ => 0
  | e+1,j => measure e (j%2^e) S

def diff (S : Word) (e j : ℕ) : ℤ :=
  (S.count (node true e j):ℤ) - S.count (node false e j)

theorem prior_empty (e j : ℕ) : prior 0 e j=0 := by
  cases e <;> simp [prior]

theorem prior_add (S T : Word) (e j : ℕ) :
    prior (S+T) e j=prior S e j + prior T e j := by
  cases e <;> simp [prior]

theorem diff_add (S T : Word) (e j : ℕ) :
    diff (S+T) e j=diff S e j+diff T e j := by
  simp [diff]
  ring

end CellCost
end
end KSFinal
