import CrestPeel

namespace LocalArity
open Polynomial Finset
noncomputable section
variable {R : Type*} [CommRing R] {x y : R}

def slice (x y : R) (n : ℕ) (t : ℕ → R) :=
  ∑ i ∈ range (n+1), t i * (x^(n-i) * y^i)

theorem staircase (x y : R) (n : ℕ) (t : ℕ → R) :
    slice x y (n+1) t = x * slice x y n t + y^(n+1)*t (n+1) := by
  unfold slice
  rw [sum_range_succ,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have he : n+1-i = n-i+1 := by have := mem_range.mp hi; omega
    rw [he,pow_succ]
    ring
  · simp [mul_comm]

variable [IsDomain R]

theorem digits (hx : Prime x) (hy : ¬ x ∣ y) {n : ℕ} {t : ℕ → R}
    (ht : slice x y n t ∈ pair x y ^ (n+1)) : ∀ i ≤ n, t i ∈ pair x y := by
  induction n with
  | zero =>
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    simpa [slice] using ht
  | succ n ih =>
    rw [staircase] at ht
    obtain ⟨ha,hb⟩ := peel hx hy (n+1) ht
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|hi
    · exact hb
    · exact ih ha i (Nat.le_of_lt_succ hi)

def powers (x y : R) (n : ℕ) (i : Fin (n+1)) := x^(n-i.val)*y^i.val

omit [IsDomain R] in
theorem index_read (x y : R) (n : ℕ) (v : Fin (n+1) → R) :
    ∃ t : ℕ → R, read (powers x y n) v = slice x y n t ∧
      ∀ i : Fin (n+1), t i = v i := by
  let t : ℕ → R := fun i => if h : i < n+1 then v ⟨i,h⟩ else 0
  have he : ∀ i : Fin (n+1), t i = v i := by
    intro i
    exact dite_eq_left i.isLt
  refine ⟨t,?_,he⟩
  rw [read,slice,←Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by rw [he]; rfl

theorem powers_test (hx : Prime x) (hy : ¬ x ∣ y) {n : ℕ}
    {I : Ideal R} (hI : I ≤ pair x y ^ (n+1)) :
    coefficients (relations (powers x y n) I) ≤ pair x y := by
  apply min_ideal.mpr
  intro v hv i
  obtain ⟨t,he,hh⟩ := index_read x y n v
  have ha : read (powers x y n) v ∈ pair x y ^ (n+1) := hI hv
  rw [he] at ha
  rw [← hh i]
  exact digits hx hy ha _ (Nat.le_of_lt_succ i.isLt)

end
end LocalArity
