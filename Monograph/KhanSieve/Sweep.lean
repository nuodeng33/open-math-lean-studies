module

public import KhanSieve.FinalTest

/-! The bounded interval branches and the complete four-pivot search. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

instance (n k e x : ℕ) : Decidable (window n k e x) := by unfold window;infer_instance

def allUp (a : ℕ) (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => p (a+i) && allUp a p i

/-- All candidate drops in the half-open interval [lo,hi), at cost at least three. -/
def drops (n k e x a b lo hi : ℕ) (p : Move → ℕ → Bool) :=
  if window n (k+1) (e+3) x then allUp lo (fun z => p ⟨a,b,z⟩ 3) (hi-lo)
  else true

def branchTest (n k e : ℕ) (q : Four) (p : Move → ℕ → Bool) :=
  p ⟨q.x,q.x,q.x+q.x⟩ 0 &&
  p ⟨q.x,q.y,q.x+q.y⟩ 1 &&
  p ⟨q.x,q.u,q.x+q.u⟩ 2 &&
  p ⟨q.x,q.v,q.x+q.v⟩ 3 &&
  (if q.x = 2*q.y then
     p ⟨q.y,q.y,q.y+q.u⟩ 2 &&
     drops n k e q.x q.y q.y (q.y+q.v) (q.y+q.u) p
   else p ⟨q.y,q.y,q.y+q.y⟩ 2) &&
  (if q.x = q.y+q.u then
     drops n k e q.x q.y q.u (q.y+q.v) q.x p
   else p ⟨q.y,q.u,q.y+q.u⟩ 3)

def sweep (n : ℕ) : ℕ → ℕ → ℕ → Four → Move → Bool
  | 0, k, e, q, p =>
      if e ≤ n+2 ∧ window n k e q.x then finalTest n e q p else true
  | j+1, k, e, q, _ =>
      if e ≤ n+2 ∧ window n k e q.x then
        branchTest n k e q (fun u d =>
          sweep n j (k+1) (e + max d (gapFee k q u.z)) (addRow q u.z) u)
      else true

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}

lemma allUp_true {p : ℕ → Bool} (h : allUp a p n = true)
    (hl : a ≤ z) (hu : z < a+n) : p z = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allUp,Bool.and_eq_true] at h
    by_cases he : z = a+n
    · rw [he];exact h.1
    exact ih h.2 (by omega)

lemma drops_true {p : Move → ℕ → Bool} (h : drops n k e x a b u v p = true)
    (hw : window n (k+1) (e+3) x) (hl : u ≤ z) (hu : z < v) :
    p ⟨a,b,z⟩ 3 = true := by
  rw [drops,ite_eq_left hw] at h
  exact allUp_true (a := u) (z := z) (n := v-u) (p := fun i => p ⟨a,b,i⟩ 3) h hl (by omega)

end
end MultiplicationBudget.KhanSieve
