import EdgeCodeParity
import Mathlib.Algebra.Module.Pi

namespace EdgeCode

variable {V : Type*} [Fintype V]

def cost (c : V → ℕ) := ∑ i, c i

def generators (C : Submodule Bit (V → Bit)) (k : ℕ) :=
  {x | x ∈ C ∧ cost (lift x) ≤ k}

def available (C : Submodule Bit (V → Bit)) (k : ℕ) :=
  Submodule.span Bit (generators C k)

inductive Build (C : Submodule Bit (V → Bit)) (k : ℕ) : (V → ℕ) → Prop where
  | start (c : V → ℕ) (allowed : parity c ∈ C) (len : cost c ≤ k) : Build C k c
  | combine {c d} (left : Build C k c) (right : Build C k d) : Build C k (c+d)
  | insert {c} (d) (prev : Build C k c) : Build C k (c+d+d)
  | erase {c} (d) (prev : Build C k (c+d+d)) : Build C k c

variable {C : Submodule Bit (V → Bit)} {k : ℕ} {c : V → ℕ}

omit [Fintype V] in
theorem remove_pair (c d : V → ℕ) :
    parity (c+d+d) = parity c := by
  rw [parity_sum, parity_sum, add_assoc, pair_cancel, add_zero]

theorem reduction (c : V → ℕ) : cost (lift (parity c)) ≤ cost c := by
  exact Finset.sum_le_sum fun i _ => by
    unfold lift parity
    rw [ZMod.val_natCast]
    exact Nat.mod_le _ _

theorem forward (h : Build C k c) : parity c ∈ available C k := by
  induction h with
  | start d hd hl => exact Submodule.subset_span ⟨hd, (reduction d).trans hl⟩
  | combine _ _ h1 h2 => rw [parity_sum]; exact Submodule.add_mem _ h1 h2
  | insert d _ he => rwa [remove_pair]
  | erase d _ he => rwa [remove_pair] at he

end EdgeCode
