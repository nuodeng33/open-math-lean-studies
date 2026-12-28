module

public import LogRank.MatchSynthesis

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Match

open Equiv Finset Matrix

variable {H L : Type} {g : ℕ} {I S U : Finset (Fin g)} {B E : Matrix H L ℝ}
  {v : H → ℝ} {w : L → ℝ}

theorem piece_factor (v : H → ℝ) (w : L → ℝ) (B E : Matrix H L ℝ)
    (hs : S ⊆ I) (z : Words H L g) :
    piece v w B E I S z =
      (∏ i ∈ S, B (z.1 i) (z.2 i)) * (∏ i ∈ I \ S, -E (z.1 i) (z.2 i)) *
        ∏ i ∈ Iᶜ, v (z.1 i) * w (z.2 i) := by
  let a (i : Fin g) := if i ∈ S then B (z.1 i) (z.2 i) else idle v w E I i (z.1 i,z.2 i)
  have hf : (∏ i ∈ I, a i) =
      (∏ i ∈ S, B (z.1 i) (z.2 i)) * (∏ i ∈ I \ S, -E (z.1 i) (z.2 i)) := by
    rw [← prod_sdiff hs, mul_comm]
    apply congrArg₂ (· * ·)
    · exact prod_congr rfl fun i hi => ite_eq_left hi
    refine prod_congr rfl fun i hi => ?_
    obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
    simp [a, hj, idle, hi]
  have hg : (∏ i ∈ Iᶜ, a i) = ∏ i ∈ Iᶜ, v (z.1 i) * w (z.2 i) := by
    refine prod_congr rfl fun i hi => ?_
    have hn := mem_compl.mp hi
    simp [a, idle, pair, hn, mt (@hs i) hn]
  change (∏ i, a i) = _
  rw [← prod_mul_prod_compl I a, hf, hg]

theorem residual_factor_pair (v : H → ℝ) (w : L → ℝ) (E : Matrix H L ℝ)
    (U : Finset (Fin g)) (z : Words H L g) :
    residual v w E U z = (∏ i ∈ U, E (z.1 i) (z.2 i)) *
      ∏ i ∈ Uᶜ, v (z.1 i) * w (z.2 i) := by
  rw [residual, prod_ite, filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff,
    compl_eq_univ_sdiff]

theorem full_expansion (h : B = E + vecMulVec v w)
    (I : Finset (Fin g)) (z : Words H L g) :
    (∑ S ∈ I.powerset, piece v w B E I S z) = pure v w g z := by
  have he (i : Fin g) :
      v (z.1 i) * w (z.2 i) = B (z.1 i) (z.2 i) + (-E (z.1 i) (z.2 i)) := by
    rw [h, Matrix.add_apply, vecMulVec_apply]
    ring
  unfold pure
  rw [← prod_mul_prod_compl I]
  conv_rhs =>
    lhs
    simp only [he, prod_add]
  rw [sum_mul]
  exact sum_congr rfl fun S hs => piece_factor v w B E (mem_powerset.mp hs) z

theorem bad_partition (hu : U ⊆ S) (hs : S ⊆ I) :
    (U ∪ (I \ S))ᶜ = (S \ U) ∪ Iᶜ := by
  ext i
  simp only [mem_compl, mem_union, mem_sdiff]
  have hx := @hu i
  have hy := @hs i
  tauto

theorem bad_expansion (h : B = E + vecMulVec v w) (hs : S ⊆ I)
    (z : Words H L g) :
    piece v w B E I S z =
      ∑ U ∈ S.powerset, (-1 : ℝ)^(I \ S).card * residual v w E (U ∪ (I \ S)) z := by
  rw [piece_factor v w B E hs]
  simp only [h, Matrix.add_apply, vecMulVec_apply]
  rw [prod_add, sum_mul, sum_mul]
  refine sum_congr rfl fun U hu => ?_
  have hU := mem_powerset.mp hu
  have hd : Disjoint U (I \ S) :=
    disjoint_left.mpr fun i hi hii => (mem_sdiff.mp hii).2 (hU hi)
  have hd' : Disjoint (S \ U) Iᶜ :=
    disjoint_left.mpr fun i hi hii => mem_compl.mp hii (hs (mem_sdiff.mp hi).1)
  have hneg : (∏ i ∈ I \ S, -E (z.1 i) (z.2 i)) =
      (-1 : ℝ)^(I \ S).card * ∏ i ∈ I \ S, E (z.1 i) (z.2 i) := by
    rw [← prod_const, ← prod_mul_distrib]
    simp
  rw [residual_factor_pair, prod_union hd, bad_partition hU hs, prod_union hd', hneg]
  ring

theorem sym_full (h : B = E + vecMulVec v w)
    (I : Finset (Fin g)) (z : Words H L g) :
    (∑ S ∈ I.powerset, sym (piece v w B E I S) z) = pure v w g z := by
  rw [← sym_sum, show (fun a => ∑ S ∈ I.powerset, piece v w B E I S a) =
    pure v w g from funext (full_expansion h I), sym_pure]

theorem sym_bad (h : B = E + vecMulVec v w) (hs : S ⊆ I) (z : Words H L g) :
    sym (piece v w B E I S) z =
      ∑ U ∈ S.powerset, (-1 : ℝ)^(I \ S).card *
        sym (residual v w E (U ∪ (I \ S))) z := by
  rw [funext (bad_expansion h hs)]
  exact sym_comb _ _ _ _

end LogRank.Match
