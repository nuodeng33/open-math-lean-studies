import KummerAxis
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

namespace CurveLift

variable {I : Type*} [Fintype I] [DecidableEq I]
open Finset

def signal (M : I → I → ℤ) (v : I → ℤ) (i : I) : ℤ := ∑ j, M i j * v j

/-- The only character-table hypothesis needed here is column orthogonality. -/
def Walsh (M : I → I → ℤ) : Prop :=
  ∀ j k, ∑ i, M i j * M i k = if j = k then 16 else 0

omit [DecidableEq I] in
theorem energyEntry (M : I → I → ℤ) (v : I → ℤ) (i : I) :
    signal M v i ^ 2 = ∑ j, ∑ k, M i j * M i k * (v j * v k) := by
  simp only [signal, pow_two, sum_mul, mul_sum]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro k hk
  ring

theorem walshEnergy {M : I → I → ℤ} (h : Walsh M) (v : I → ℤ) :
    ∑ i, signal M v i ^ 2 = 16 * ∑ j, v j ^ 2 := by
  simp_rw [energyEntry]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  simp_rw [← sum_mul, h j]
  simp [ite_mul, pow_two]

omit [DecidableEq I] in
def live (f : I → ℤ) := univ.filter fun i => f i ≠ 0

omit [DecidableEq I] in
theorem countEnergy (f : I → ℤ) (hf : ∀ i, f i = 0 ∨ f i = 4 ∨ f i = -4) :
    (∑ i, f i^2) = (live f).card * (16 : ℤ) := by
  rw [← sum_filter_of_ne (p := fun i => f i ≠ 0) (by
    intro i _ hh h0
    exact hh (by simp [h0]))]
  have eq : (∑ i ∈ live f, f i^2) = ∑ _i ∈ live f, (16 : ℤ) := by
    apply sum_congr rfl
    intro i hi
    have hne := (mem_filter.mp hi).2
    rcases hf i with h0|h4|h4
    · exact False.elim (hne h0)
    · norm_num [h4]
    · norm_num [h4]
  simpa [live] using eq

theorem sixCharacters {M : I → I → ℤ} {v : I → ℤ} (h : Walsh M)
    (t : (∑ j, v j^2) = 6)
    (s : ∀ i, signal M v i = 0 ∨ signal M v i = 4 ∨ signal M v i = -4) :
    (live (signal M v)).card = 6 := by
  have he := countEnergy _ s
  rw [walshEnergy h, t] at he
  omega

theorem cannotMatch {M : I → I → ℤ} {v : I → ℤ} (h : Walsh M)
    (t : (∑ j, v j^2) = 6)
    (s : ∀ i, signal M v i = 0 ∨ signal M v i = 4 ∨ signal M v i = -4)
    (A B : Finset I) (ha : A.card ≤ 2) (hb : B.card ≤ 2) :
    ∃ i, signal M v i ≠ 0 ∧ i ∉ A ∧ i ∉ B := by
  by_contra he
  have sub : live (signal M v) ⊆ A ∪ B := by
    intro i hi
    have hx := (mem_filter.mp hi).2
    by_contra hn
    exact he ⟨i,hx,fun z => hn (mem_union_left _ z),fun z => hn (mem_union_right _ z)⟩
  have hle := (card_le_card sub).trans (card_union_le _ _)
  rw [sixCharacters h t s] at hle
  omega

end CurveLift
