import FiberLimit
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace TraceLimit

variable {F : Type*} [Field F] [CharZero F]

def row (h k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (h+1), (-1:ℤ)^i * Nat.choose h i * Nat.choose (21-h) (k-i) *
    (if i ≤ k then 1 else 0)

def pairCount (h k : ℕ) : ℤ := row h k - row h (k+1) + if h = k then 1024 else 0

set_option maxRecDepth 3000 in
theorem fourEight :
    (pairCount 4 0 = -12 ∧ pairCount 4 4 = 1212 ∧ pairCount 4 8 = -2040) ∧
    (pairCount 8 0 = -4 ∧ pairCount 8 4 = -108 ∧ pairCount 8 8 = 856) := by
  decide

def swapCondition (h : ℕ) (x y z : F) :=
  (pairCount h 0 : F)*x + (pairCount h 4 : F)*y + (pairCount h 8 : F)*z = 0

theorem ratio {x y z : F} (ha : swapCondition 4 x y z) (hb : swapCondition 8 x y z) :
    x = 133*z ∧ y = 3*z := by
  obtain ⟨⟨f,g,h⟩,⟨u,v,w⟩⟩ := fourEight
  rw [swapCondition,f,g,h] at ha
  rw [swapCondition,u,v,w] at hb
  norm_num at ha hb
  constructor
  · linear_combination (-9/512)*ha + (-101/512)*hb
  · linear_combination (1/1536)*ha - (1/512)*hb

theorem each {x y z : F} (ha : swapCondition 4 x y z) (hb : swapCondition 8 x y z)
    (hn : ¬(x = 0 ∧ y = 0 ∧ z = 0)) : x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
  obtain ⟨hx,hy⟩ := ratio ha hb
  have hz : z ≠ 0 := fun h => hn (by simp [hx,hy,h])
  rw [hx,hy]
  exact ⟨mul_ne_zero (by norm_num) hz,mul_ne_zero (by norm_num) hz,hz⟩

end TraceLimit
