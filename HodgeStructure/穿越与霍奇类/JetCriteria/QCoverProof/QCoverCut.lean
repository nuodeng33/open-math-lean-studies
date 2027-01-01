import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
namespace QCover

variable {I : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]

omit [Fintype I] in
/-- A block carries slots of positive middle weights. Its allowed dimension
is at most the weight in every slot, even with distinct source varieties. -/
theorem blockBound (w : ∀ i, J i → ℕ) (d : I → ℕ)
    (pair : ∀ i, 2 ≤ Fintype.card (J i))
    (le : ∀ i j, d i ≤ w i j) (i : I) :
    2*d i ≤ Fintype.card (J i)*d i ∧
    Fintype.card (J i)*d i ≤ ∑ j, w i j := by
  refine ⟨Nat.mul_le_mul_right _ (pair i), ?_⟩
  simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] using
    (sum_le_sum (s := univ) (fun j _ => le i j))

/-- Matching the Borel--Moore degree forces *every* block to be a pair,
each with the precise slot weight. -/
theorem pairs (w : ∀ i, J i → ℕ) (d : I → ℕ)
    (pair : ∀ i, 2 ≤ Fintype.card (J i))
    (pos : ∀ i j, 0 < w i j)
    (le : ∀ i j, d i ≤ w i j)
    (base : ℕ)
    (bm : 2*base+(∑ i, ∑ j, w i j) ≤ 2*(base+∑ i, d i)) :
    (∀ i, Fintype.card (J i) = 2 ∧ ∀ j, w i j = d i) ∧
    ∑ i, Fintype.card (J i) = 2*Fintype.card I := by
  have first (i : I) := blockBound w d pair le i
  rw [mul_add,Nat.add_le_add_iff_left,mul_sum] at bm
  have bound : ∀ i ∈ (univ : Finset I), 2*d i ≤ ∑ j, w i j :=
    fun i _ => (first i).1.trans (first i).2
  have every := (sum_eq_sum_iff_of_le bound).mp
    (le_antisymm (sum_le_sum bound) bm)
  have result (i : I) : Fintype.card (J i) = 2 ∧ ∀ j, w i j = d i := by
    have step := every i (mem_univ i)
    have mid := le_antisymm (first i).2 (step.symm.le.trans (first i).1)
    have flat : ∀ j, w i j = d i := by
      have clean : (∑ _ : J i, d i) = ∑ j, w i j := by
        simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] using mid
      exact fun j => ((sum_eq_sum_iff_of_le (s:=univ)
        (fun v _ => le i v)).mp clean j (mem_univ j)).symm
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp ((show 0 < 2 from by decide).trans_le (pair i))
    have hp : 0 < d i := (pos i j).trans_eq (flat j)
    exact ⟨le_antisymm (Nat.le_of_mul_le_mul_right
      (mid.le.trans step.ge) hp) (pair i), flat⟩
  refine ⟨result, ?_⟩
  simp only [fun i => (result i).1,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
  exact Nat.mul_comm _ _

end QCover
