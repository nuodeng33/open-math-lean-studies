import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace TraversalArithmetic

open Finset

abbrev Bit := ZMod 2

@[simp] theorem bit_twice (x : Bit) : x + x = 0 := by
  exact (show ∀ y : Bit, y + y = 0 from by decide) x

theorem bit_sum_zero {x y : Bit} (h : x + y = 0) : x = y := by
  revert h x y
  decide

theorem bit_mix (u v x y : Bit) :
    u * x + v * y + (u * y + v * (x + 1)) = (u + v) * (x + y) + v := by
  ring

def Independent (m : ℕ) (A : ℕ → Bit) : Prop :=
  ∀ (c : ℕ → Bit) (b : Bit), (∀ t, ∑ i ∈ range m, c i * A (t+i) = b) →
    ∀ i < m, c i = 0

theorem halve (m : ℕ) (A : ℕ → Bit) (h : ∀ i, A (i+(m+m)) = A i + 1)
    (ih : Independent m (fun j => A j + A (j+m))) :
    Independent (m+m) A := by
  intro c b hc
  have split (t : ℕ) :
      ∑ i ∈ range m, (c i * A (t+i) + c (i+m) * A (t+i+m)) = b := by
    specialize hc t
    rw [sum_range_add] at hc
    rw [sum_add_distrib]
    simpa only [Nat.add_comm m, Nat.add_assoc] using hc
  have shifted (t : ℕ) :
      ∑ i ∈ range m, (c i * A (t+i+m) + c (i+m) * (A (t+i)+1)) = b := by
    refine Eq.trans (sum_congr rfl ?_) (split (t+m))
    intro i _
    rw [show t + m + i = t + i + m by omega, Nat.add_assoc (t+i) m m, h]
  have pair : ∀ i < m, c i + c (i+m) = 0 := by
    apply ih (fun i => c i + c (i+m)) (∑ i ∈ range m, c (i+m))
    intro t
    apply bit_sum_zero
    rw [← sum_add_distrib]
    simp_rw [← bit_mix]
    rw [sum_add_distrib, split, shifted, bit_twice]
  have eqpair (i : ℕ) (hi : i < m) : c i = c (i+m) := bit_sum_zero (pair i hi)
  have first : ∀ i < m, c i = 0 := by
    apply ih c b
    intro t
    refine Eq.trans (sum_congr rfl ?_) (split t)
    intro i hi
    rw [← eqpair i (mem_range.mp hi), mul_add]
  intro i hi
  by_cases hlo : i < m
  · exact first i hlo
  · have ht : i - m < m := by omega
    have h' := eqpair (i-m) ht
    rw [show i - m + m = i by omega] at h'
    exact h'.symm.trans (first (i-m) ht)

theorem shifted_independent (k : ℕ) (A : ℕ → Bit)
    (h : ∀ i, A (i + 2^k) = A i + 1) : Independent (2^k) A := by
  induction k generalizing A with
  | zero =>
    intro c b hc i hi
    have he : i = 0 := by norm_num at hi; omega
    subst i
    have h₁ := hc 0
    have h₂ := hc 1
    have h₃ := h 0
    simp only [pow_zero, zero_add, add_zero, sum_range_one] at h₁ h₂ h₃
    rw [h₃, mul_add, mul_one, h₁] at h₂
    exact add_left_cancel (h₂.trans (add_zero b).symm)
  | succ k ih =>
    rw [pow_succ, mul_two] at h ⊢
    apply halve _ A h
    apply ih
    intro j
    rw [Nat.add_assoc, h]
    ring

theorem five_step (k : ℕ) :
    ∃ r : ℕ, 5^(2^k) = 1 + 2^(k+2) * (1 + 2*r) := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r + 2^k * (1 + 2*r)^2, ?_⟩
    rw [pow_succ (2 : ℕ) k, pow_mul, hr]
    ring

theorem five_odd (k : ℕ) : (5^k : Bit) = 1 := by
  rw [show (5 : Bit) = 1 by decide, one_pow]

def FloorBits (k j : ℕ) : Bit := ↑(5^j / 2^(k+2) : ℕ)

theorem floor_flip (k j : ℕ) :
    FloorBits k (j + 2^k) = FloorBits k j + 1 := by
  obtain ⟨r, hr⟩ := five_step k
  have he : 5^(j+2^k) = 5^j + 2^(k+2) * (5^j * (1+2*r)) := by
    rw [pow_add, hr]
    ring
  unfold FloorBits
  rw [he, Nat.add_mul_div_left _ _ (by exact pow_pos (by decide) _)]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [five_odd, show (2 : Bit) = 0 by decide, zero_mul, add_zero, one_mul]

theorem powers_of_five (k : ℕ) : Independent (2^k) (FloorBits k) :=
  shifted_independent k (FloorBits k) (floor_flip k)

end TraversalArithmetic
