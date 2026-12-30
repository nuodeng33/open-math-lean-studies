import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic

namespace ForestCost

def signed (b : Bool) (a : ℤ) := if b then a else -a

def size (a : ℤ) := max a (-a)

def adjusted (b : Bool) (w : ℕ) (a : ℤ) := max 0 (min (w:ℤ) (-signed b a))

def charge (w : ℕ) (b s t : Bool) : ℤ :=
  if s || (b == t) then (w:ℤ) else -(w:ℤ)

theorem valid (w : ℕ) (b : Bool) (a : ℤ) :
    0 ≤ adjusted b w a ∧ adjusted b w a ≤ (w:ℤ) := by
  unfold adjusted
  omega

theorem bound (w : ℕ) (b s t : Bool) (a x : ℤ) (hx : 0 ≤ x) (hw : x ≤ w) :
    signed t a + charge w b s t ≤
    w + size (a+signed b x) + signed s x := by
  cases s <;> cases b <;> cases t <;> simp [size,signed,charge] <;> omega

theorem respond (w : ℕ) (b s : Bool) (a : ℤ) :
    ∃ t, signed t a + charge w b s t =
    w + size (a+signed b (adjusted b w a)) + signed s (adjusted b w a) := by
  cases s with
  | true =>
    refine ⟨decide (0 ≤ a),?_⟩
    cases b <;> by_cases h : 0 ≤ a <;> simp [adjusted,signed,charge,size,h] <;> omega
  | false =>
    refine ⟨decide (0 ≤ a+signed b (w:ℤ)),?_⟩
    cases b
    · by_cases h : 0 ≤ a+(-(w:ℤ)) <;> simp [adjusted,signed,charge,size,h] <;> omega
    · by_cases h : 0 ≤ a+(w:ℤ) <;> simp [adjusted,signed,charge,size,h] <;> omega

end ForestCost
