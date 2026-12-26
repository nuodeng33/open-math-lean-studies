module

public import Fourteen.Basic

/-!
# Polynomial certificates with a single exceptional entry

Each tuple lists coefficients in ascending order. The columns have degree at
most two and the forms have degree at most four. Every prescribed positive
entry has strictly positive coefficients. The permanent zeros are polynomial
identities. The exceptional entry has the common quadratic factor 16 + 16u - u².
-/

@[expose] public section
set_option autoImplicit false

namespace Fourteen.LimitFamily

abbrev Quad := ℤ × ℤ × ℤ
abbrev Quart := ℤ × ℤ × ℤ × ℤ × ℤ
abbrev Sext := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

def add (x y : Sext) : Sext :=
  (x.1 + y.1,
   x.2.1 + y.2.1,
   x.2.2.1 + y.2.2.1,
   x.2.2.2.1 + y.2.2.2.1,
   x.2.2.2.2.1 + y.2.2.2.2.1,
   x.2.2.2.2.2.1 + y.2.2.2.2.2.1,
   x.2.2.2.2.2.2 + y.2.2.2.2.2.2)

def mul (x : Quart) (y : Quad) : Sext :=
  (x.1 * y.1,
   x.1 * y.2.1 + x.2.1 * y.1,
   x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2.1 * y.1,
   x.2.1 * y.2.2 + x.2.2.1 * y.2.1 + x.2.2.2.1 * y.1,
   x.2.2.1 * y.2.2 + x.2.2.2.1 * y.2.1 + x.2.2.2.2 * y.1,
   x.2.2.2.1 * y.2.2 + x.2.2.2.2 * y.2.1,
   x.2.2.2.2 * y.2.2)

def pairing (x : Fin 5 → Quart) (y : Fin 5 → Quad) : Sext :=
  add (add (add (add (mul (x 0) (y 0)) (mul (x 1) (y 1)))
    (mul (x 2) (y 2))) (mul (x 3) (y 3))) (mul (x 4) (y 4))

def positive (z : Sext) : Prop :=
  0 < z.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2.1 ∧ 0 < z.2.2.2.1 ∧
    0 < z.2.2.2.2.1 ∧ 0 < z.2.2.2.2.2.1 ∧ 0 < z.2.2.2.2.2.2

/-- Both examples use the same certificate format. -/
structure Table (m n : ℕ) where
  points : Fin n → Fin 5 → Quad
  forms : Fin m → Fin 5 → Quart
  mask : Fin m → Fin n → Bool
  row : Fin m
  col : Fin n
  weight : Quart

namespace Table

variable {m n : ℕ} (d : Table m n)

def good (f : Fin m) (i : Fin n) : Bool :=
  let z := pairing (d.forms f) (d.points i)
  if f = d.row ∧ i = d.col then decide (z = mul d.weight (16,16,-1))
  else if d.mask f i then decide (z = (0,0,0,0,0,0,0))
  else
    letI : Decidable (positive z) := by unfold positive; infer_instance
    decide (positive z)

abbrev Verified : Prop :=
  (∀ f i, d.good f i = true) ∧ d.mask d.row d.col = true ∧
    0 < d.weight.1 ∧ 0 < d.weight.2.1 ∧ 0 < d.weight.2.2.1 ∧
    0 < d.weight.2.2.2.1 ∧ 0 < d.weight.2.2.2.2

end Table
end Fourteen.LimitFamily
