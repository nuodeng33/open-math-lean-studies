import OrbitSigns.Boundary
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Order.Basic

namespace OrbitSigns
open Finset

variable {N I : Type*} [AddGroup N] [Fintype I] (φ : I → N →+ Bit)
variable (t : I → Bit) (w : I → ℕ)

def weight : ℤ := ∑ i, (w i : ℤ)

def score (n : N) : ℤ :=
  ∑ i, if φ i n = t i then (w i : ℤ) else -(w i : ℤ)

def loss (n : N) (b : Bit) : ℤ :=
  ∑ i, if φ i n + b = t i then (0 : ℤ) else (w i : ℤ)

theorem loss_nonneg (n : N) (b : Bit) : 0 ≤ loss φ t w n b := by
  apply sum_nonneg
  intro i _
  split <;> omega

theorem shift_profile (n : N) (b : Bit) :
    weight w - 2 * loss φ t w n b =
        if b = 0 then score φ t w n else -score φ t w n := by
  unfold weight loss score
  rw [mul_sum, ← sum_sub_distrib]
  split
  · subst b
    apply sum_congr rfl
    intro i _
    rw [add_zero]
    split <;> omega
  · rename_i hb
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    have flip : φ i n + b = t i ↔ φ i n ≠ t i := by
      rcases split_bit (φ i n) with hi | hi <;>
        rcases split_bit (t i) with hj | hj <;>
          rw [hi, hj, (split_bit b).resolve_left hb] <;> decide
    rw [if_congr flip rfl rfl]
    by_cases h : φ i n = t i <;> simp [h]
    omega

theorem loss_lower (n : N) (b : Bit) :
    weight w - 2 * loss φ t w n b ≤ |score φ t w n| := by
  rw [shift_profile]
  split
  · exact le_abs_self _
  · exact neg_le_abs _

theorem choose_direction (n : N) :
    ∃ b : Bit, weight w - 2 * loss φ t w n b = |score φ t w n| := by
  rcases le_total 0 (score φ t w n) with h | h
  · exact ⟨0, by rw [shift_profile, ite_eq_left rfl, abs_of_nonneg h]⟩
  · exact ⟨1, by rw [shift_profile, ite_eq_right one_ne_zero, abs_of_nonpos h]⟩

theorem score_bound (n : N) : |score φ t w n| ≤ weight w := by
  obtain ⟨b,hb⟩ := choose_direction φ t w n
  have := loss_nonneg φ t w n b
  omega

theorem zero_loss {n : N} {b : Bit} (hpos : ∀ i, 0 < w i) :
    loss φ t w n b = 0 ↔ ∀ i, φ i n + b = t i := by
  have hlt (i : I) (_ : i ∈ (univ : Finset I)) :
      0 ≤ if φ i n + b = t i then (0 : ℤ) else (w i : ℤ) := by
    split <;> omega
  rw [loss, sum_eq_zero_iff_of_nonneg hlt]
  constructor
  · intro h i
    specialize h i (mem_univ i)
    split at h
    · assumption
    · have := hpos i
      omega
  · intro h i _
    exact ite_eq_left (h i)

def Achieved : Prop := ∃ n, |score φ t w n| = weight w

theorem achieve_iff (hpos : ∀ i, 0 < w i) : Achieved φ t w ↔ Test φ t := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨b,hb⟩ := choose_direction φ t w n
    exact ⟨n,b,(zero_loss φ t w hpos).mp (by omega)⟩
  · rintro ⟨n,b,h⟩
    have hz := (zero_loss φ t w hpos).mpr h
    have hlo := loss_lower φ t w n b
    have hhi := score_bound φ t w n
    exact ⟨n,by omega⟩

theorem signed_criterion (hpos : ∀ i, 0 < w i) :
    Achieved φ t w ↔ ∀ S : Finset I, Closed φ S → ∑ i ∈ S, t i = 0 := by
  rw [achieve_iff φ t w hpos, test_iff]

end OrbitSigns
