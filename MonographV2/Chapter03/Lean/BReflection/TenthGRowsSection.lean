import BReflection.TenthGRowsData
open Polynomial
namespace MultiplicationBudget.BReflection.TenthG
open BRowBridge OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000
variable {K : Type} [Field K] [CharZero K]

lemma centered_from_coeff (p : K[X]) (n : ℕ) (hn : 0<n) (hb : p.natDegree≤n) (ht : p.coeff n=1) (hp : p.coeff (n-1)=0) : Centered p n := by
  have hd : p.natDegree=n:=natDegree_eq_of_le_of_coeff_ne_zero hb (by rw[ht];exact one_ne_zero)
  refine ⟨?_,hd,?_⟩
  · change p.coeff p.natDegree=1; rw[hd,ht]
  · rw [nextCoeff_of_natDegree_pos (hd.symm ▸ hn),hd,hp]

lemma nfT_center (w : Input K) : Centered (nfT w) 12 := by
  apply centered_from_coeff _ _ (by decide)
  · unfold nfT; compute_degree!
  · simp only [nfT,coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  · simp only [nfT,coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
lemma nfV_center (w : Input K) : Centered (nfV w) 8 := by
  apply centered_from_coeff _ _ (by decide)
  · unfold nfV; compute_degree!
  · simp only [nfV,coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  · simp only [nfV,coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
lemma nfD_center (w : Input K) : Centered (nfD w) 12 := by
  apply centered_from_coeff _ _ (by decide)
  · unfold nfD; compute_degree!
  · simp only [nfD,coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  · simp only [nfD,coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
lemma nfO_center (w : Input K) : Centered (nfO w) 8 := by
  apply centered_from_coeff _ _ (by decide)
  · unfold nfO; compute_degree!
  · simp only [nfO,coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
  · simp only [nfO,coeff_add,coeff_C_mul,coeff_X_pow]; norm_num

lemma nf_divT (w : Input K) : (X^32 : K[X]) /ₘ nfT w = nfQ1 w ∧ (X^32 : K[X]) %ₘ nfT w=nfR1 w := by
  apply div_modByMonic_unique _ _ (nfT_center w).monic
  constructor
  · apply Polynomial.funext; intro q
    simp only [nfR1,nfT,nfQ1,eval_add,eval_mul,eval_pow,eval_C,eval_X]
    ring
  · exact degree_lt_of_bound (by unfold nfR1; compute_degree!) (nfT_center w).monic (nfT_center w).degree (by decide : 11<12)
lemma nf_divQ1 (w : Input K) : nfQ1 w /ₘ nfT w=nfV w ∧ nfQ1 w %ₘ nfT w=nfP w := by
  apply div_modByMonic_unique _ _ (nfT_center w).monic
  constructor
  · apply Polynomial.funext; intro q
    simp only [nfP,nfT,nfV,nfQ1,eval_add,eval_mul,eval_pow,eval_C,eval_X]
    ring
  · exact degree_lt_of_bound (by unfold nfP; compute_degree!) (nfT_center w).monic (nfT_center w).degree (by decide : 11<12)
lemma nf_divV (w : Input K) : nfT w /ₘ nfV w=nfW w ∧ nfT w %ₘ nfV w=nfL w := by
  apply div_modByMonic_unique _ _ (nfV_center w).monic
  constructor
  · apply Polynomial.funext; intro q
    simp only [nfL,nfV,nfW,nfT,eval_add,eval_mul,eval_pow,eval_C,eval_X]
    ring
  · exact degree_lt_of_bound (by unfold nfL; compute_degree!) (nfV_center w).monic (nfV_center w).degree (by decide : 7<8)

lemma nf_actualV_of_T (w : Input K) : vOf (X^32) (nfT w)=nfV w := by
  unfold vOf; rw [(nf_divT w).1,(nf_divQ1 w).1]
lemma nf_actualP_of_T (w : Input K) : pOf (X^32) (nfT w)=nfP w := by
  unfold pOf; rw [(nf_divT w).1,(nf_divQ1 w).2]
lemma nf_actualW_of_T (w : Input K) : wOf (X^32) (nfT w)=nfW w := by
  unfold wOf; rw [nf_actualV_of_T,(nf_divV w).1]
lemma nf_actualL_of_T (w : Input K) : lOf (X^32) (nfT w)=nfL w := by
  unfold lOf; rw [nf_actualV_of_T,(nf_divV w).2]
lemma nf_actualT (w : Input K) : sectionT (X^32) (source w)=nfT w := by
  have hy : Centered (X^32:K[X]) 32 := centered_from_coeff _ _ (by decide) (by compute_degree!) (by norm_num [coeff_X_pow]) (by norm_num [coeff_X_pow])
  apply section_agrees hy
  refine ⟨nfT_center w,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    try simp only [source,nf_actualV_of_T,nf_actualW_of_T,nf_actualP_of_T,nf_actualL_of_T,hOf]
    simp only [nfT,nfL,nfP,nfV,nfW,coeff_add,coeff_C_mul,coeff_X_pow]; norm_num
lemma nf_actualVC (w : Input K) : secV (X^32) (source w)=nfV w := by unfold secV; rw [nf_actualT,nf_actualV_of_T]
lemma nf_actualWC (w : Input K) : secW (X^32) (source w)=nfW w := by unfold secW; rw [nf_actualT,nf_actualW_of_T]
lemma nf_actualD (w : Input K) : secD (X^32) (source w)=nfD w := by
  unfold secD; rw [nf_actualT,nf_actualWC]; apply Polynomial.funext; intro q
  simp only [dFactor,source,nfT,nfW,nfD,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  ring
lemma nf_actualO (w : Input K) : secC (X^32) (source w)=nfO w := by
  unfold secC; rw [nf_actualVC,nf_actualWC]; apply Polynomial.funext; intro q
  simp only [cFactor,lowCorr,wbar,source,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X]
  simp only [nfV,nfW,nfO,eval_add,eval_mul,eval_pow,eval_C,eval_X,coeff_add,coeff_C_mul,coeff_X_pow]; norm_num; ring

end
end MultiplicationBudget.BReflection.TenthG
