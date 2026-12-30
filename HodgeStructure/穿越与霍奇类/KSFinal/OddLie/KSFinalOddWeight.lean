import KSFinalOddDiagonal

namespace KSFinal
noncomputable section
namespace OddLie



/-- Weights on subsets of odd size give a left certificate extracting
    the coefficient at the empty subset from a two-axis derivative. -/
def wt (m : ℕ) (u v : ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | n+2 => (((n+1:ℕ):ℚ) * v * wt m u v n) / (((m-(n+1):ℕ):ℚ)*u)

theorem wt_even (m : ℕ) (u v : ℚ) (r : ℕ) (h : r%2=0) : wt m u v r=0 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 => rfl
    | 1 => omega
    | n+2 =>
      rw [wt,ih n (by omega) (by omega),mul_zero,zero_div]

def coefficient (m : ℕ) (u v : ℚ) (r : ℕ) :=
  (r:ℚ)*(v*wt m u v (r-1)) + ((m-r:ℕ):ℚ)*(-u*wt m u v (r+1))

theorem cancel (m : ℕ) (hm : m%2=1) (u v : ℚ) (hu : u≠0)
    (r : ℕ) (hr : r≤m) (hp : 0<r) : coefficient m u v r=0 := by
  by_cases he : r=m
  · subst r
    simp [coefficient,wt_even m u v (m-1) (by omega)]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hc : ((m-(n+1):ℕ):ℚ) ≠ 0 := by exact_mod_cast (show m-(n+1)≠0 by omega)
  rw [coefficient,Nat.succ_eq_add_one,Nat.add_sub_cancel,
      show n+1+1=n+2 from rfl]
  simp only [wt]
  field_simp
  ring

variable {P : Type} [DecidableEq P]

def jump (R : Finset P) (p : P) : Finset P :=
  if p∈R then R.erase p else insert p R

theorem jump_mem (S : Finset P) (p : P) (hp : p∈S) (R : Finset P) (hr : R∈S.powerset) :
    jump R p∈S.powerset := by
  have hh := Finset.mem_powerset.mp hr
  rw [jump,Finset.mem_powerset]
  split
  · exact Finset.Subset.trans (Finset.erase_subset _ _) hh
  exact Finset.insert_subset hp hh

theorem jump_jump (R : Finset P) (p : P) : jump (jump R p) p=R := by
  by_cases h : p∈R
  · simp [jump,h,Finset.insert_erase h]
  simp [jump,h,Finset.erase_insert h]

theorem reindex (S : Finset P) (p : P) (hp : p∈S) (u v : ℚ)
    (f : Finset P → ℚ) (w : ℕ → ℚ) :
    ∑ R∈S.powerset, w R.card * ((if p∈R then -u else v) * f (jump R p)) =
      ∑ R∈S.powerset, (if p∈R then v*w (R.card-1) else -u*w (R.card+1))*f R := by
  apply Finset.sum_bij' (fun R _ => jump R p) (fun R _ => jump R p) (jump_mem S p hp)
    (jump_mem S p hp) (fun R _ => jump_jump R p) (fun R _ => jump_jump R p)
  intro R _
  by_cases h : p∈R
  · rw [jump,ite_eq_left h,ite_eq_left h,ite_eq_right (Finset.notMem_erase _ _),
      Finset.card_erase_add_one h]
    ring
  rw [jump,ite_eq_right h,ite_eq_right h,ite_eq_left (Finset.mem_insert_self _ _),
    Finset.card_insert_of_notMem h,Nat.add_sub_cancel]
  ring

end OddLie
end
end KSFinal
