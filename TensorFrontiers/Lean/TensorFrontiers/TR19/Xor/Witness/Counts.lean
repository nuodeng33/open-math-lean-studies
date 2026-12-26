module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Vector.Basic

/-!
# An eight-entry recurrence for XOR multiplicities

Store all eight counts of the tail before processing the first dimension.
The recurrence takes eight times the sum of the dimensions in additions.
-/

@[expose] public section
set_option autoImplicit false

namespace TensorFrontiers.TR19.Xor

/-- The unique low three bits required of the tail. -/
def source (j : Fin 8) (i : ℕ) : Fin 8 :=
  ⟨(j.val ^^^ i) % 8, Nat.mod_lt _ (by decide)⟩

/-- One vector per suffix. No list of tensor indices is materialized. -/
def histogram : (d : ℕ) → (Fin d → ℕ) → List.Vector ℕ 8
  | 0, _ => List.Vector.ofFn fun j => if j = 0 then 1 else 0
  | d + 1, n =>
    let prev := histogram d (fun k => n k.succ)
    List.Vector.ofFn fun j => ∑ i : Fin (n 0), prev.get (source j i.val)

/-- Number of input tuples with prescribed XOR in the low three bits. -/
def counts (d : ℕ) (n : Fin d → ℕ) (j : Fin 8) : ℕ := (histogram d n).get j

@[simp] theorem counts_zero (n : Fin 0 → ℕ) (j : Fin 8) :
    counts 0 n j = if j = 0 then 1 else 0 := by
  rw [counts, histogram, List.Vector.get_ofFn]

@[simp] theorem counts_succ {d : ℕ} (n : Fin (d + 1) → ℕ) (j : Fin 8) :
    counts (d + 1) n j =
      ∑ i : Fin (n 0), counts d (fun k => n k.succ) (source j i.val) := by
  rw [counts, histogram, List.Vector.get_ofFn]
  rfl

end TensorFrontiers.TR19.Xor
