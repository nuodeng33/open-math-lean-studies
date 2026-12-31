import OddSliceCoefficient
import WindowCore
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

/-! Odd power sums on one line of characters. No lower bound on the
    characteristic is used once a surviving weight has been supplied. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace OddSlice

variable {I F : Type*} [Fintype I] [Field F]

theorem leading (x w : I → F) (T : Finset F) (n : ℕ)
    (ht : n < T.card)
    (ok : ∀ t ∈ T, (∑ i, (x i + w i * t)^n) = 0) :
    (∑ i, (w i)^n) = 0 := by
  let f := fun i => C (x i) + C (w i) * X
  have deg (i : I) : (f i).natDegree ≤ 1 := by
    unfold f
    rw [natDegree_C_add]
    exact natDegree_mul_le.trans (by simp)
  have allzero : (∑ i, (f i)^n) = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ T
    · intro t h
      rw [eval_finsetSum]
      simpa only [f, eval_pow, eval_add, eval_C, eval_mul, eval_X] using ok t h
    · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ ?_) ht
      exact fun i _ => (natDegree_pow_le_of_le n (deg i)).trans (by simp)
  have top (i : I) : ((f i)^n).coeff n = w i ^ n := by
    have he : (f i).coeff 1 = w i := by simp [f]
    simpa only [Nat.mul_one, he] using (coeff_pow_of_natDegree_le (m:=n) (deg i))
  have e := congrArg (fun P : F[X] => P.coeff n) allzero
  simpa only [finsetSum_coeff, top, coeff_zero] using e

def frequencies (w : I → F) : Finset F :=
  (univ.image fun i => w i ^ 2).filter fun t => t ≠ 0 ∧ t ≠ 1

def signal (w : I → F) (t : F) : F :=
  ∑ i with w i ^ 2 = t, w i * (w i ^ 2 - 1)

theorem moments (w : I → F) (j : ℕ) :
    ∑ t ∈ frequencies w, signal w t * t^j =
      (∑ i, w i ^ (2*j+3)) - ∑ i, w i ^ (2*j+1) := by
  let freq := fun i => (w i)^2
  let E := univ.image freq
  let term := fun i => w i * (w i ^ 2 - 1)
  have hmem : ∀ i ∈ univ, freq i ∈ E := fun i hi => mem_image_of_mem _ hi
  have ht (i : I) : term i * freq i ^ j = w i ^ (2*j+3) - w i ^ (2*j+1) := by
    unfold term freq
    rw [pow_add, pow_add, pow_mul]
    ring
  calc
    _ = ∑ t ∈ E, signal w t * t^j := by
      refine sum_subset (filter_subset _ _) ?_
      intro t he hn
      have h01 : t = 0 ∨ t = 1 := by
        by_contra! h
        exact hn (mem_filter.mpr ⟨he,h⟩)
      suffices h : signal w t = 0 by rw [h, zero_mul]
      apply sum_eq_zero
      intro i hi
      have h := (mem_filter.mp hi).2
      rcases h01 with h0 | h1
      · have x : w i = 0 := eq_zero_of_pow_eq_zero (h.trans h0)
        rw [x, zero_mul]
      · rw [h, h1, sub_self, mul_zero]
    _ = ∑ t ∈ E, ∑ i with freq i = t, term i * freq i ^ j := by
      apply sum_congr rfl
      intro t _
      unfold signal
      rw [sum_mul]
      exact sum_congr rfl fun i h => by
        rw [(show freq i = t from (mem_filter.mp h).2)]
    _ = ∑ i, term i * freq i ^ j := sum_fiberwise_of_maps_to hmem _
    _ = _ := by simp only [ht, sum_sub_distrib]

theorem window_bound (x w : I → F) (T : Finset F)
    (odd : ∀ t ∈ T, ∀ j : ℕ, (∑ i, (x i + w i * t)^(2*j+1)) = 0)
    (mass : ∃ t ∈ frequencies w, signal w t ≠ 0) :
    T.card ≤ 2 * (frequencies w).card + 1 := by
  have hz : (0:F) ∉ frequencies w := fun h => (mem_filter.mp h).2.1 rfl
  obtain ⟨j,hj,hn⟩ := OrderWindow.visible (frequencies w) hz (signal w) 0 mass
  rw [zero_add, moments] at hn
  by_contra! h
  have h₁ : 2*j+1 < T.card := by omega
  have h₃ : 2*j+3 < T.card := by omega
  have z₁ := leading x w T _ h₁ (fun t ht => odd t ht j)
  have z₃ := leading x w T _ h₃ (fun t ht => by
    rw [show 2*j+3 = 2*(j+1)+1 by omega]
    exact odd t ht (j+1))
  exact hn (by rw [z₁,z₃,sub_self])

end OddSlice
end
