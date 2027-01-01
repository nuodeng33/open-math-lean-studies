import MoFlip
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Basic

namespace SignalPair
open Finset
variable {I : Type} [Fintype I] {M : I → I → ℤ} {t h r : ℤ} {x y : I → ℤ}

theorem select (a : I) (w : window (Fintype.card I) t r) :
    ∃ μ : I → ℤ, Sgn μ ∧ μ a = 1 ∧ ∑ j, μ j = 1-t := by
  classical
  let m := Fintype.card I
  let k := ((m : ℤ) - t - 1).toNat / 2
  obtain ⟨pt,_,lt,par⟩ := w
  have c : k ≤ (univ.erase a).card := by
    rw [card_erase_of_mem (mem_univ a),card_univ]
    unfold k m
    omega
  obtain ⟨s,hs,sz⟩ := exists_subset_card_eq c
  have an : a ∉ s := fun ha => notMem_erase a univ (hs ha)
  let q := insert a s
  refine ⟨fun i => (if i ∈ q then (2:ℤ) else 0) - 1,?_,?_,?_⟩
  · intro i
    by_cases r : i ∈ q <;> simp [r]
  · simp [q]
  · rw [sum_sub_distrib, ← sum_filter]
    rw [show univ.filter (fun j => j ∈ q) = q by ext; simp]
    simp only [sum_const, nsmul_eq_mul, card_univ, q, card_insert_of_notMem an, sz]
    unfold k m
    omega

theorem bits {u : I → ℤ} (s : Sgn u) :
    |∑ i, u i| ≤ Fintype.card I ∧
      (∑ i, u i) % 2 = (Fintype.card I : ℤ) % 2 := by
  have w : ∑ i : I, (1:ℤ) = Fintype.card I := by simp
  have p : (2:ℤ) ∣ (∑ i, u i) - (Fintype.card I:ℤ) := by
    rw [← w,← sum_sub_distrib]
    apply dvd_sum
    intro i _
    have := s i
    omega
  refine ⟨?_,by omega⟩
  rw [← w]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i _
  have := s i
  rw [abs_le]
  omega

theorem plus {u : I → ℤ} (s : Sgn u) {a : I} (h₁ : u a = 1) :
    2 - (Fintype.card I : ℤ) ≤ ∑ i, u i := by
  classical
  have w : 2 ≤ ∑ i, (u i + 1) := by
    have e := single_le_sum (s := univ) (f := fun i => u i + 1)
      (fun i _ => by have := s i; omega) (mem_univ a)
    omega
  rw [sum_add_distrib] at w
  simp at w
  omega

end SignalPair
