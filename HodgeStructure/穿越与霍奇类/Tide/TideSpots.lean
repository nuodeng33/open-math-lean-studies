import TideAtom

namespace ShortLevel
open Finset
noncomputable section
variable {n : ℕ} [NeZero n]

def spot (i : ZMod n) (z : ℚ) : Vec n := fun j => if j=i then z else 0

theorem spot_size (i : ZMod n) (z : ℚ) : size (spot i z)=|z| := by
  simp [size,spot,apply_ite abs]

omit [NeZero n] in
theorem spot_atom {x : Vec n} (h : atom x) :
    ∃ i z, (z=1 ∨ z= -1) ∧ x=spot i z := by
  obtain ⟨i,hi,he⟩ := h
  refine ⟨i,x i,hi,?_⟩
  funext j
  by_cases hj : j=i
  · simp [spot,hj]
  · simp [spot,hj,he j hj]

omit [NeZero n] in
theorem small_distinct (hn : 5 ≤ n) :
    (0:ZMod n) ≠ 1 ∧ (0:ZMod n) ≠ 2 ∧ (0:ZMod n) ≠ 3 ∧ (0:ZMod n) ≠ 4 := by
  have hl : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → (0:ZMod n) ≠ i := by
    intro i hi hj e
    have hs := congrArg ZMod.val e
    rw [ZMod.val_zero,ZMod.val_natCast_of_lt (by omega)] at hs
    omega
  exact ⟨by simpa using hl 1 (by decide) (by decide),by simpa using hl 2 (by decide) (by decide),
    by simpa using hl 3 (by decide) (by decide),by simpa using hl 4 (by decide) (by decide)⟩

omit [NeZero n] in
theorem distinct_five (hn : 5 ≤ n) (j : ZMod n) :
    j-2 ≠ j-1 ∧ j-2 ≠ j ∧ j-2 ≠ j+1 ∧ j-2 ≠ j+2 ∧
    j-1 ≠ j ∧ j-1 ≠ j+1 ∧ j-1 ≠ j+2 ∧
    j ≠ j+1 ∧ j ≠ j+2 ∧ j+1 ≠ j+2 := by
  obtain ⟨h1,h2,h3,h4⟩ := small_distinct hn
  repeat' apply And.intro
  all_goals
    intro h
    first | exact h1 (by linear_combination h) | exact h2 (by linear_combination h) |
      exact h3 (by linear_combination h) | exact h4 (by linear_combination h)

end
end ShortLevel
