import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic

namespace PrimeDebit

def primes : List ℕ := [5,7,11,13,17,19]

def Hit (p r a : ℕ) : Prop :=
    0 < a ∧ 2*a < p ∧ Nat.gcd a p = 1 ∧
    0 < (a*r)%p ∧ 0 < (a*(p+1-r))%p ∧
    (a*r)%p + (a*(p+1-r))%p = a

instance (p r a : ℕ) : Decidable (Hit p r a) := by
  unfold Hit
  infer_instance

def scan (p r : ℕ) := (List.range p).find? (fun a => decide (Hit p r a))

def good (p r : ℕ) : Bool :=
  if 3 ≤ r ∧ 2*r ≤ p+1 then
    match scan p r with
      | none => false
      | some a => decide (Hit p r a)
  else true

theorem all : primes.all (fun p => (List.range p).all (good p)) = true := by
  decide

theorem result {p r : ℕ} (lp : p ∈ primes) (a : 3 ≤ r) (b : 2*r ≤ p+1) :
    ∃ k, scan p r = some k ∧ Hit p r k := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp all p lp) r
      (List.mem_range.mpr (by omega))
  unfold good at h
  simp only [a,b,and_self,ite_true] at h
  cases e : scan p r with
  | none => simp [e] at h
  | some k =>
    rw [e] at h
    exact ⟨k,rfl,of_decide_eq_true h⟩

end PrimeDebit
