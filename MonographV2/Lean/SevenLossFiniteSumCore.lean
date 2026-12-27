import SevenLossStepOpaque
import SevenVolumeSum24
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Order.Interval.Finset.Nat
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 1000000
private theorem fold_add_sum (f:ℕ→ℕ) (L:List ℕ) (a:ℕ) :
    L.foldl (fun acc k=>acc+f k) a=a+(L.map f).sum := by
  induction L generalizing a with
  | nil => simp
  | cons k ks ih => simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons]; omega

attribute [local irreducible] actualCellContribution contribution cell cellRaw losses sum24 List.range List.foldl slots
theorem contribution_actual_sum (n m:ℕ) :
    contribution n m=∑ k∈Finset.range 288,actualCellContribution n m k := by
  rw [contribution_as_fold]
  have h:volumeStep n m=fun a k=>a+actualCellContribution n m k := by
    funext a k
    exact volumeStep_actual_add n m a k
  rw [h,fold_add_sum,zero_add,←List.sum_toFinset _ (List.nodup_range : (List.range 288).Nodup),
    List.toFinset_range]

theorem sum24_actual_sum (f:ℕ→ℕ) : sum24 f=∑ m∈Finset.range 24,f (m+1) := by
  rw [←fold24,fold_add_sum,zero_add,←List.sum_toFinset _ (List.nodup_range : (List.range 24).Nodup),
    List.toFinset_range]

private theorem last_anchor_sum (f:ℕ→ℕ) :
    (∑ m∈Finset.range 24, if m+1=24 then 48*f (m+1) else 0)=48*f 24 := by
  rw [Finset.sum_eq_single 23]
  · rfl
  · intro m hm hne
    have hn : m+1≠24 := by omega
    simp only [hn,ite_false]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

theorem actualCellContribution_mix (n k:ℕ) :
    (∑ m∈Finset.range 24,actualCellContribution n (m+1) k)=
      (∑ m∈Finset.range 24,(cell n (m+1) k).2)+48*(cell n 24 k).1 := by
  simp only [actualCellContribution,Finset.sum_add_distrib]
  rw [last_anchor_sum (fun m=>(cell n m k).1)]

#print axioms contribution_actual_sum
#print axioms actualCellContribution_mix
#print axioms sum24_actual_sum
end
end ChapterSixVolume
