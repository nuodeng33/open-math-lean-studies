import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace FermatLane

abbrev Word := Fin 110 → ℤ

def at110 (i : ℕ) : Fin 110 := ⟨i % 110, Nat.mod_lt _ (by decide)⟩

def unit (i : ℕ) : Word := Pi.single (at110 i) 1

def col (i : Fin 20) : ℕ := 16 + 2 * i.val

def seed : Word :=
  unit 1 + unit 31 + unit 81 + unit 91 + unit 71 + unit 55

variable {A : Type*} [AddCommGroup A]

def pair (v : ℕ → A) (j : ℕ) : A := v j + v (110-j)

def dist (v : ℕ → A) (p a : ℕ) : A :=
  v (p*a) - ((List.range p).map (fun j => v (a+j*(110/p)))).sum

inductive Rule : Word → Prop
  | origin : Rule (unit 0)
  | half : Rule (unit 55)
  | reflect (j : ℕ) (hj : 1 ≤ j) (hl : j < 55) : Rule (pair unit j)
  | fibre (p a : ℕ) (hp : p=2 ∨ p=5 ∨ p=11)
      (ha : 1 ≤ a) (hb : a < 110/p) : Rule (dist unit p a)

def base := Submodule.span ℤ {x : Word | Rule x}
def enlarged := base ⊔ Submodule.span ℤ {seed}
def free : (Fin 20 → ℤ) →ₗ[ℤ] Word :=
  ∑ i : Fin 20, (LinearMap.proj i).smulRight (unit (col i))

def big := enlarged ⊔ LinearMap.range free

end FermatLane
