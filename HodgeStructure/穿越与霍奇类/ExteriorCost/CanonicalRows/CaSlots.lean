import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

namespace CanonicalRows

variable {ι V A K : Type} [DecidableEq ι] [Ring A] [Field K] [Algebra K A]

def slots (s : Finset ι) : List (ι → A) → A
  | [] => 1
  | a :: α => ∑ i ∈ s, a i * slots (s.erase i) α

theorem slots_nil (s : Finset ι) : slots s ([] : List (ι → A)) = 1 := rfl

theorem slots_cons (s : Finset ι) (a : ι → A) (α : List (ι → A)) :
    slots s (a :: α) = ∑ i ∈ s, a i * slots (s.erase i) α := rfl

structure Data (ι V A K : Type) [Ring A] [Field K] [Algebra K A] where
  pair : V → V → K
  odd : V → ι → A
  pt : ι → A
  anti : ∀ w v i j, i ≠ j → odd w i * odd v j = -(odd v j * odd w i)
  same : ∀ w v i, odd w i * odd v i = pair w v • pt i
  even : ∀ i v j, pt i * odd v j = odd v j * pt i
  top : ∀ i v, pt i * odd v i = 0
  central : ∀ i j, pt i * pt j = pt j * pt i
  square : ∀ i, pt i * pt i = 0

end CanonicalRows
