import FermatLaneRoots

namespace FermatLane

variable {R : Type*} [CommRing R]

def IsRoot (a b c t x : R) : Prop := x^5 - a*x^4 + b*x^3 - c*x^2 + t*x = 1

theorem power_step {a b c t x : R} (h : IsRoot a b c t x) (n : ℕ) :
    x^(n+5) = a*x^(n+4) - b*x^(n+3) + c*x^(n+2) - t*x^(n+1) + x^n := by
  unfold IsRoot at h
  simp only [pow_add]
  linear_combination x^n * h

variable (x0 x1 x2 x3 x4 : R)

local notation "A" => e1 x0 x1 x2 x3 x4
local notation "B" => e2 x0 x1 x2 x3 x4
local notation "C" => e3 x0 x1 x2 x3 x4
local notation "T" => e4 x0 x1 x2 x3 x4
local notation "X" => [x0,x1,x2,x3,x4]

theorem in_list_root (he : e5 x0 x1 x2 x3 x4 = 1) {s : R}
    (hs : s ∈ X) : IsRoot A B C T s := by
  have idn :
      s^5 - A*s^4 + B*s^3 - C*s^2 + T*s - e5 x0 x1 x2 x3 x4 =
        (s-x0)*(s-x1)*(s-x2)*(s-x3)*(s-x4) := by
    unfold e1 e2 e3 e4 e5
    ring
  unfold IsRoot
  rw [← he, ← sub_eq_zero, idn]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl <;> simp

end FermatLane
