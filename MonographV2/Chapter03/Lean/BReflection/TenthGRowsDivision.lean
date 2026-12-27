import BReflection.TenthGRowsSection
open Polynomial
namespace MultiplicationBudget.BReflection.TenthG
open BRowBridge OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000
variable {K : Type} [Field K] [CharZero K]

lemma nf_divD (w : Input K) : (X^32:K[X]) /ₘ nfD w=nfQ2 w ∧ (X^32:K[X]) %ₘ nfD w=nfR2 w := by
  apply div_modByMonic_unique _ _ (nfD_center w).monic
  constructor
  · apply Polynomial.funext; intro q
    simp only [nfR2,nfD,nfQ2,eval_add,eval_mul,eval_pow,eval_C,eval_X]
    ring
  · exact degree_lt_of_bound (by unfold nfR2; compute_degree!) (nfD_center w).monic (nfD_center w).degree (by decide : 11<12)
lemma nf_divQ2 (w : Input K) : nfQ2 w /ₘ nfO w=nfLast w ∧ nfQ2 w %ₘ nfO w=nfS w := by
  apply div_modByMonic_unique _ _ (nfO_center w).monic
  constructor
  · apply Polynomial.funext; intro q
    simp only [nfS,nfO,nfLast,nfQ2,eval_add,eval_mul,eval_pow,eval_C,eval_X]
    ring
  · exact degree_lt_of_bound (by unfold nfS; compute_degree!) (nfO_center w).monic (nfO_center w).degree (by decide : 7<8)
lemma nf_actualS (w : Input K) : secS (X^32) (source w)=nfS w := by
  unfold secS secQuot; rw [nf_actualD,nf_actualO,(nf_divD w).1,(nf_divQ2 w).2]
lemma nf_actualR (w : Input K) : secRsub (X^32) (source w)=nfR2 w-C ((nfR2 w).coeff 8)*nfO w := by
  unfold secRsub secBeta secR; rw [nf_actualD,nf_actualO,(nf_divD w).2]


end
end MultiplicationBudget.BReflection.TenthG
