import Mathlib.Data.Int.Basic

/-! Fixed-coordinate exterior products for C × C. The parity computation
    uses the concatenated ordered basis. Any repeated letter gives zero.
    The geometric reduction to these top coefficients is by hand. -/

namespace Triad

abbrev Word := List ℕ
abbrev Form := List (ℤ × Word)

def factor (i : ℕ) : Word → ℤ
  | [] => 1
  | j :: t =>
    if i = j then 0
    else if i < j then factor i t
    else -(factor i t)

def sign : Word → ℤ
  | [] => 1
  | i :: t => factor i t * sign t

def coeff (w : Word) : ℤ :=
  if w.length = 8 ∧ w.all (· < 8) then sign w else 0

def top (s : Form) : ℤ :=
  s.foldl (fun a k => a + k.1 * coeff k.2) 0

def wedge (s t : Form) : Form :=
  s.flatMap fun x => t.map fun y => (x.1 * y.1, x.2 ++ y.2)

def sub (s t : Form) : Form :=
  s ++ t.map fun y => (-y.1, y.2)

def x (i : ℕ) : Form := [(1,[i])]
def y (i : ℕ) : Form := [(1,[i+4])]
def z (i : ℕ) : Form := x i ++ y i

def first (f : ℕ → Form) : Form :=
  wedge (f 0) (f 1) ++ wedge (f 2) (f 3)
def second (f : ℕ → Form) : Form :=
  sub (wedge (f 0) (f 2)) (wedge (f 1) (f 3))
def third (f : ℕ → Form) : Form :=
  wedge (f 0) (f 3) ++ wedge (f 1) (f 2)

def mixed : Form := (List.range 4).flatMap fun i => wedge (x i) (y i)
def point (f : ℕ → Form) : Form :=
  wedge (wedge (f 0) (f 1)) (wedge (f 2) (f 3))

def tri (a b c : (ℕ → Form) → Form) : ℤ :=
  top (wedge (wedge (a x) (b y)) (wedge (c z) mixed))

set_option maxHeartbeats 1300000

theorem e123 : tri first second third = -4 := by decide +kernel
theorem e132 : tri first third second = 4 := by decide +kernel
theorem e213 : tri second first third = 4 := by decide +kernel
theorem e231 : tri second third first = -4 := by decide +kernel
theorem e312 : tri third first second = -4 := by decide +kernel
theorem e321 : tri third second first = 4 := by decide +kernel

def alternating : ℤ :=
  tri first second third - tri first third second - tri second first third +
  tri second third first + tri third first second - tri third second first

theorem orient : alternating = -24 := by
  unfold alternating
  rw [e123, e132, e213, e231, e312, e321]
  decide

theorem contraction (m : ℤ) :
    (-6)^3 * tri first second third * m = 864 * m := by
  rw [e123]
  rfl

theorem nonzero (m : ℤ) (hm : 0 < m) :
    (-6)^3 * alternating * m ≠ 0 := by
  rw [orient]
  change 5184 * m ≠ 0
  omega

def mm : Form := wedge mixed mixed

theorem fourth : top (wedge mm mm) = 24 := by decide +kernel

theorem single :
    [x,y,z].map (fun f => top (wedge (point f) mm)) = [0,0,0] := by decide +kernel

theorem pairs :
    [top (wedge (point x) (point y)), top (wedge (point y) (point z)),
     top (wedge (point z) (point x))] = [1,1,1] := by decide +kernel

def d (f : ℕ → Form) : Form :=
  sub (wedge (f 0) (f 1)) (wedge (f 2) (f 3))
def e (f : ℕ → Form) : Form :=
  wedge (f 0) (f 2) ++ wedge (f 1) (f 3)
def f (u : ℕ → Form) : Form :=
  sub (wedge (u 0) (u 3)) (wedge (u 1) (u 2))

theorem negative : tri d e f = 4 := by decide +kernel

def coefficient (a : Form) (u : Word) : ℤ :=
  top (wedge a [(1,u)])

def basis2 : List Word := [[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]

theorem dualCross :
    basis2.map (coefficient (wedge mm (d y))) =
    (basis2.map (coefficient (wedge (d x) (point y)))).map (2*·) := by decide +kernel

theorem diagonal :
    basis2.map (coefficient (wedge (d y) (point z))) =
    basis2.map (coefficient (wedge (d x) (point y))) := by decide +kernel

theorem vanish :
    [top (wedge (wedge (d y) mixed) (point z)),
     top (wedge (wedge (d x) mixed) (point z))] = [0,0] := by decide +kernel

theorem charge :
    (-9 : ℤ) * (-5 - 4) = 81 ∧
    (-9 : ℤ) * (1 - 4) = 27 ∧
    (-9 : ℤ) * (1 + 20) = -189 ∧
    (-12 : ℤ) - 3 * 8^2 = -204 ∧
    (-189 : ℤ) - (-204) = 15 ∧
    (-3 : ℤ) * (-189 + 27 * (-8) * (-2) + 81 * (-68)) = 15795 := by decide

end Triad