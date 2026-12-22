module

public import Variations.Echelon

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open Module Submodule ReverseBounds BudgetAsymptotics.Circuit

variable {K : Type} [Field K] [CharZero K] {A B C : Finset ℕ} {i j n m M N b : ℕ}
  {P : Route K} {W V : Space K} {v w : K[X]} {Γ : Finset K}

lemma vary_sum (d : Diff K) (A : Finset ℕ) (x : ℕ → K[X]) :
    vary d (∑ j ∈ A, x j) = ∑ j ∈ A, vary d (x j) := by
  ext i
  rw [coeff_vary,finsetSum_coeff,finsetSum_coeff,map_sum]
  exact Finset.sum_congr rfl fun j _ => (coeff_vary ..).symm

namespace Route

/-- A right-echelon row stripped of earlier batches. Its lift lies in W
and its within-batch coefficients are the only extra scalars to fix. -/
structure Row (P : Route K) (W : Space K) (M N i : ℕ) (w : K[X]) (Γ : Finset K) : Prop where
  old : P.product i - w ∈ P.V i
  lift : w ∈ W ⊔ low K M
  card : Γ.card ≤ 2*N
  vary : ∀ d ∈ P.freeze ⊤ i, (∀ a ∈ Γ, d a = 0) → vary d w = vary d (P.product i)

lemma Valid.make_row (h : P.Valid b n) (hi : i < n) (small : B.card ≤ 2*N)
    (hp : P.product i ∈ (W ⊔ low K M) ⊔ collect P.product (prior B i)) :
    ∃ w Γ, P.Row W M N i w Γ := by
  classical
  obtain ⟨w,hw,u,hu,he⟩ := Submodule.mem_sup.mp hp
  obtain ⟨c,hc⟩ := (mem_span_image_finset_iff_exists_fun' K).mp hu
  let Γ := (prior B i).image c
  have old : u ∈ P.V i := by
    apply (show collect P.product (prior B i) ≤ P.V i from ?_) hu
    exact collected fun j hj => h.product_mem (Finset.mem_filter.mp hj).2 hi.le
  refine ⟨w,Γ,⟨by rw [←he,add_sub_cancel_left];exact old,hw,?_,?_⟩⟩
  · exact Finset.card_image_le.trans ((Finset.card_filter_le ..).trans small)
  intro d fixed kills
  rw [←he,vary_add,←hc,vary_sum]
  have e (j : ℕ) (hj : j ∈ prior B i) : vary d (c j • P.product j) = 0 := by
    have lt := (Finset.mem_filter.mp hj).2
    rw [vary_smul,P.product_fixed fixed lt,kills _ (Finset.mem_image_of_mem c hj),
      zero_smul,smul_zero,add_zero]
  rw [Finset.sum_eq_zero e,add_zero]

omit [CharZero K] in
lemma Valid.degree_lower (h : P.Valid b n) (hi : i < n) (hv : v ∈ P.V i) :
    P.z i ≤ (P.product i-v).natDegree := by
  by_contra! low
  let q := P.product i-P.adjust i
  have small : (P.product i-v).natDegree < q.natDegree := low
  have eq : (q-(P.product i-v)).natDegree = P.z i :=
    natDegree_sub_eq_left_of_natDegree_lt small
  have mem : q-(P.product i-v) ∈ P.V i := by
    rw [show q-(P.product i-v)=v-P.adjust i by unfold q;ring]
    exact (P.V i).sub_mem hv (h.reduced hi).old
  have nz : q-(P.product i-v) ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at eq
    have := h.z_pos hi
    omega
  exact h.fresh hi (eq ▸ (h.pivots hi.le).mem mem nz)

lemma Row.height (row : P.Row W M N i w Γ) (h : P.Valid b n) (hi : i < n) :
    P.z i ≤ w.natDegree := by
  simpa only [sub_sub_cancel] using h.degree_lower hi row.old

lemma Row.mem (row : P.Row W M N i w Γ) (h : P.Valid b n) (lt : i < j) (hj : j ≤ n) :
    w ∈ P.V j := by
  have old := h.mono lt.le hj row.old
  simpa only [sub_sub_cancel] using (P.V j).sub_mem (h.product_mem lt hj) old

end Route

end
end MultiplicationBudget.Variations
