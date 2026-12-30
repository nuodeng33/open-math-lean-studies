module

public import LogRank.BrookRotateOrth

/-! Estimate the crossed term uniformly on all real polynomial columns of bounded degree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {d k n m : ℕ}
    {T : Matrix I (V × J) ℝ} {δ : ℝ}

variable {X : J → FieldOf I}

theorem current_le (ht : Cost T 1) (hr : Cost (Exchange.turn T) (δ^2))
    (hδ : 0 ≤ δ) (hx : ∀ j, Within k (X j)) (hk : k ≤ d) :
    current d T X ≤ (1+(k:ℝ)*δ) * vsq d X := by
  choose Y hy he using fun j => (hx j).decompose
  have hC : current d T X =
      ∑ n ∈ range (k+1), current d T (fun j => Y j n) := by
    unfold current
    rw [sum_comm (s := range _)]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm (s := range _)]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_comm (s := range _)]
    exact sum_congr rfl fun v _ => by
      rw [he j,he l,stream_by_degree T j l v (hy j) (hy l) hk]
  have hV : vsq d X =
      ∑ n ∈ range (k+1), vsq d (fun j => Y j n) := by
    unfold vsq
    rw [sum_comm (s := range _)]
    exact sum_congr rfl fun j _ => by rw [he j,sqMean_by_degree (hy j) hk]
  rw [hC,hV,Finset.mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hnk : n ≤ k := Nat.le_of_lt_succ (mem_range.mp hn)
  exact (current_form_le ht hr hδ (fun j => hy j n) (hnk.trans hk)).trans
    (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnk) hδ))
      (vsq_nn _))

theorem sqMean_shift {F : FieldOf I} (hf : Within k F) (hk : k ≤ d) (hm : k ≤ m) :
    sqMean d F = sqMean m F := by
  obtain ⟨X,hx,rfl⟩ := hf.decompose
  rw [sqMean_by_degree hx hk,sqMean_by_degree hx hm]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨U,hU,h⟩ := (hx n).rep
  have hnk : n ≤ k := Nat.le_of_lt_succ (mem_range.mp hn)
  rw [← h,poly_pair (hnk.trans hk) U hU,poly_pair (hnk.trans hm) U hU]

end LogRank.Square.Fast.Brook
