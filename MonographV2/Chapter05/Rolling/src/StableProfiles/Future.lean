module

public import StableProfiles.Sample

@[expose] public section
namespace MultiplicationBudget.StableProfiles
open ReverseBounds LocalFlags Finset MeasureTheory
noncomputable section

namespace Sample

variable (P : Sample)

lemma change_order (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ P.s, ∑ j ∈ P.post i, f i j = ∑ j ∈ P.s, ∑ i ∈ P.pre j, f i j := by
  simp only [pre,post,sum_filter]
  rw [sum_comm]

lemma split (f : ℕ → ℝ) {i : ℕ} (hi : i ∈ P.s) :
    ∑ j ∈ P.pre i, f j + f i + ∑ j ∈ P.post i, f j = ∑ j ∈ P.s, f j := by
  have one : f i = ∑ j ∈ P.s, if i = j then f j else 0 := by
    rw [sum_ite_eq,ite_eq_left hi]
  simp only [pre,post,sum_filter]
  conv_lhs => arg 1;arg 2;rw [one]
  rw [←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  rcases lt_trichotomy i j with h|rfl|h
  · rw [ite_eq_right h.not_gt,ite_eq_right h.ne,ite_eq_left h,zero_add,zero_add]
  · simp
  rw [ite_eq_left h,ite_eq_right h.ne',ite_eq_right h.not_gt,add_zero,add_zero]

/-- All rows can be treated via the future profile. The reverse
deviation estimate holds in both regimes of the later row. -/
theorem future :
    ∑ i ∈ P.s, ∑ j ∈ P.post i, (P.g i).dev (P.g j) ≤
      ∑ i ∈ P.s, (P.S i+2*(P.g i).h*P.Q i) := by
  rw [P.change_order (fun i j => (P.g i).dev (P.g j))]
  apply sum_le_sum
  intro j hj
  exact (sum_le_sum (fun i _ => (P.g j).reverse_le (P.g i))).trans (P.deviation_bound hj)

lemma to_double (f : ℕ → ℕ → ℝ) (symm : ∀ i j, f i j = f j i) :
    ∑ i ∈ P.s, ∑ j ∈ P.s, f i j =
      ∑ i ∈ P.s, f i i + 2*∑ i ∈ P.s, ∑ j ∈ P.pre i, f i j := by
  have h : ∑ i ∈ P.s, ∑ j ∈ P.post i, f i j =
      ∑ i ∈ P.s, ∑ j ∈ P.pre i, f i j := by
    rw [P.change_order f]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => symm ..
  calc
    _ = ∑ i ∈ P.s, ((∑ j ∈ P.pre i, f i j)+f i i+∑ j ∈ P.post i, f i j) :=
      sum_congr rfl fun i hi => (P.split (f i) hi).symm
    _ = _ := by rw [sum_add_distrib,sum_add_distrib,h];ring

end Sample

end
end MultiplicationBudget.StableProfiles
