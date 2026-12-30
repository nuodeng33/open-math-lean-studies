import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

namespace HyperModel

abbrev Vec := Fin 20 → ℤ
abbrev Probe := List (Fin 20 × ℤ)

def read (p : Probe) (v : Vec) := (p.map fun a => a.2 * v a.1).sum

def quad (v : Vec) :=
  v 0 * v 1 + v 2 * v 3 + v 4 * v 5 + v 6 * v 7 + v 8 * v 9 + v 10 * v 11 + v 12 * v 13 + v 14 * v 15 + v 16 * v 17 + v 18 * v 19

def total {m : ℕ} (b : Fin m → Vec) : Vec :=
  fun j => (List.ofFn fun i => b i j).sum

def Valid {m : ℕ} (b : Fin m → Vec) (l : Fin m → Probe) : Prop :=
  (∀ i, quad (b i) = 1 ∧ b i 18 = 0 ∧ b i 19 = 0) ∧
  quad (total b) = 1 ∧ ∀ i j, read (l i) (b j) = if i = j then 1 else 0

end HyperModel
