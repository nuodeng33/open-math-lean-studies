import SevenAnchorMixtureActual
import SevenMixedPrefixLaw
open scoped BigOperators ENNReal
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2000000

def rowPureAnchor (n k:ℕ) (r:ℕ×ℕ×ℕ) : ℝ :=
  anchorLower (scaleNat U (rad n k r.1)) (scaleNat U (r.2.1+(k+1)*r.2.2))

def anchorIndexProduct (n k:ℕ) (rows:List (ℕ×ℕ×ℕ)) (a:ℕ) : ℝ :=
  ∏ i∈Finset.range rows.length,
    if i=a then rowPureAnchor n k rows[i]! else rowOrd n k rows[i]!

theorem ordinaryProduct_index (n k:ℕ) (rows:List (ℕ×ℕ×ℕ)) :
    ordinaryProduct n k rows = ∏ i∈Finset.range rows.length,rowOrd n k rows[i]! := by
  induction rows with
  | nil => simp [ordinaryProduct]
  | cons r rs ih =>
    simp only [ordinaryProduct,List.length_cons,Finset.prod_range_succ',List.getElem!_cons_succ,List.getElem!_cons_zero,← ih]
    ring

private theorem anchorIndexProduct_zero (n k:ℕ) (r:ℕ×ℕ×ℕ) (rs:List (ℕ×ℕ×ℕ)) :
    anchorIndexProduct n k (r::rs) 0 = rowPureAnchor n k r * ordinaryProduct n k rs := by
  unfold anchorIndexProduct
  rw [List.length_cons,Finset.prod_range_succ']
  simp only [Nat.succ_ne_zero,ite_false,List.getElem!_cons_succ,List.getElem!_cons_zero,ite_true,←ordinaryProduct_index]
  ring

private theorem anchorIndexProduct_succ (n k a:ℕ) (r:ℕ×ℕ×ℕ) (rs:List (ℕ×ℕ×ℕ)) :
    anchorIndexProduct n k (r::rs) (a+1) = rowOrd n k r * anchorIndexProduct n k rs a := by
  unfold anchorIndexProduct
  rw [List.length_cons,Finset.prod_range_succ']
  simp only [Nat.add_right_cancel_iff,List.getElem!_cons_succ,List.getElem!_cons_zero,Nat.zero_ne_add_one,ite_false]
  ring

/-- Exact sum over every single-anchor choice, with its original slot
weight 44-j. This identifies the arithmetic G recurrence with the
published mixture, not a new probability model. -/
theorem weightedSingleAnchor_index (n k:ℕ) (rows:List (ℕ×ℕ×ℕ)) :
    weightedSingleAnchor n k rows =
      ∑ a∈Finset.range rows.length, ((44-rows[a]!.1:ℕ):ℝ)*anchorIndexProduct n k rows a := by
  induction rows with
  | nil => simp [weightedSingleAnchor]
  | cons r rs ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    simp only [List.getElem!_cons_succ,List.getElem!_cons_zero,anchorIndexProduct_zero,anchorIndexProduct_succ,weightedSingleAnchor]
    unfold rowAnchor rowPureAnchor
    rw [ih,Finset.mul_sum]
    have hs : (∑ a∈Finset.range rs.length, rowOrd n k r*(((44-rs[a]!.1:ℕ):ℝ)*anchorIndexProduct n k rs a)) =
        ∑ a∈Finset.range rs.length, ((44-rs[a]!.1:ℕ):ℝ)*(rowOrd n k r*anchorIndexProduct n k rs a) := by
      apply Finset.sum_congr rfl
      intro a _; ring
    rw [hs]
    ring

theorem descProduct_index (p:ℕ→ℝ≥0∞) (n:ℕ) : descProduct p n=∏ i∈Finset.range n,p i := by
  induction n with
  | zero => simp [descProduct]
  | succ n ih => rw [descProduct,Finset.prod_range_succ,ih,mul_comm]

#print axioms ordinaryProduct_index
#print axioms weightedSingleAnchor_index
#print axioms descProduct_index
end
end ChapterSixVolume
