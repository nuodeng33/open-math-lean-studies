module

public import TensorFrontiers.TR10.Cubic.Upper.Check.Core

/-! Executable tests on the ordered tetrahedra. Only increasing input edges are read. -/

@[expose] public section
set_option autoImplicit false
namespace TensorFrontiers.TR10.Cubic.Upper.Check

variable {n m : ℕ}

def all4 (q : Fin 4 → Bool) : Bool := q 0 && q 1 && q 2 && q 3

def edge (x : Edges n) (a : Fin 4) (i j : Fin n) : ℤ :=
  if i.val < j.val then x a i j
  else if j.val < i.val then -x a j i else 0

/-- The value in the last channel is fixed by the sum condition. -/
def twice (b : Edges n) (a : Fin 4) (i j : Fin n) : ℤ :=
  if a.val = 3 then -(edge b 0 i j + edge b 1 i j + edge b 2 i j)
  else edge b a i j

def mass (f : Edges n) (o i : Fin n) : ℤ :=
  edge f 0 o i + edge f 1 o i + edge f 2 o i + edge f 3 o i

def triangle (f b : Edges n) (o i j : Fin n) : Bool :=
  all4 fun a =>
    ((tag i == some a) || (tag j == some a) ||
      (edge f a o j - edge f a o i == edge f a i j)) &&
    (twice b a i j - twice b a o j + twice b a o i ==
      mass f o i * edge f a o j - edge f a o i * mass f o j)

def adjacent (T : Fin 4 → Fin n) (near : Near n) (i : Fin 4) : Bool :=
  match tag (T i) with
  | none => true
  | some a => all4 fun j => near (T j) == some a

def collar (T : Fin 4 → Fin n) (f b : Edges n) (near : Near n) (i : Fin 4) : Bool :=
  match near (T i) with
  | none => true
  | some a => all4 fun j => all4 fun e =>
    (twice b e (T 0) (T j) == 0) && ((e == a) || (edge f e (T 0) (T j) == 0))

def ordered (T : Fin 4 → Fin n) : Bool :=
  decide (12 ≤ (T 2).val) || decide (12 ≤ (T 3).val) ||
    ((T 3).val % 3 == ((T 2).val + 1) % 3)

/-- Test just the three triangles containing the first vertex. -/
def valid (F : Faces n m) (f b : Edges n) (near : Near n) (u : Fin m) : Bool :=
  let T := F u
  decide (12 ≤ (T 0).val) && decide (12 ≤ (T 1).val) &&
    ordered T && all4 (adjacent T near) && all4 (collar T f b near) &&
    triangle f b (T 0) (T 1) (T 2) && triangle f b (T 0) (T 1) (T 3) &&
    triangle f b (T 0) (T 2) (T 3)

def det (x y z : Fin 3 → ℤ) : ℤ :=
  x 0 * (y 1 * z 2 - y 2 * z 1) -
  x 1 * (y 0 * z 2 - y 2 * z 0) +
  x 2 * (y 0 * z 1 - y 1 * z 0)

def path (T : Fin 4 → Fin n) (f : Edges n) (a : Fin 4) : Fin 3 → ℤ :=
  ![edge f a (T 0) (T 1), edge f a (T 1) (T 2), edge f a (T 2) (T 3)]

def cupTerm (F : Faces n m) (f : Edges n) (u : Fin m) : ℤ :=
  let T := F u
  if all4 (fun i => decide (12 ≤ (T i).val)) then
    det (path T f 0) (path T f 1) (path T f 2)
  else 0

def group (i : Fin 12) : Fin 4 := ⟨i.val / 3, by omega⟩
def offset (i : Fin 12) (d : ℕ) : Fin 3 := ⟨(i.val + d) % 3, by omega⟩

def hits (T : Fin 4 → Fin n) (i : Fin 12) : Bool :=
  ((T 2).val == 3 * (group i).val + (offset i 1).val) &&
    ((T 3).val == 3 * (group i).val + (offset i 2).val)

def periodTerm (F : Faces n m) (f : Edges n) (i : Fin 12) (u : Fin m) : ℤ :=
  if hits (F u) i then edge f (group i) (F u 1) (F u 0) else 0

end TensorFrontiers.TR10.Cubic.Upper.Check
