module

public import LogRank.JetContractions

/-! Associativity still holds when either intermediate concatenation is too long. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable [Fintype Z]

open scoped Classical in
theorem merge_left_total (a b c w : Key Z d) :
    (∑ i, merge Z d w (i,c) * merge Z d i (a,b)) =
      if w.val = a.val ++ b.val ++ c.val then 1 else 0 := by
  classical
  rcases le_or_gt (a.val.length + b.val.length) d with h|h
  · simp only [mul_comm _ (merge Z d _ (a,b))]
    rw [merge_read a b h (fun i => merge Z d w (i,c))]
    rfl
  have hh : w.val ≠ a.val ++ b.val ++ c.val := by
    intro he
    have hj := w.property
    rw [he,List.length_append,List.length_append] at hj
    omega
  rw [ite_eq_right hh]
  simp [merge_too_long _ _ _ h]

open scoped Classical in
theorem merge_right_total (a b c w : Key Z d) :
    (∑ i, merge Z d w (a,i) * merge Z d i (b,c)) =
      if w.val = a.val ++ (b.val ++ c.val) then 1 else 0 := by
  classical
  rcases le_or_gt (b.val.length + c.val.length) d with h|h
  · simp only [mul_comm _ (merge Z d _ (b,c))]
    rw [merge_read b c h (fun i => merge Z d w (a,i))]
    rfl
  have hh : w.val ≠ a.val ++ (b.val ++ c.val) := by
    intro he
    have hj := w.property
    rw [he,List.length_append,List.length_append] at hj
    omega
  simp [merge_too_long _ _ _ h,hh]

theorem merge_assoc (a b c w : Key Z d) :
    (∑ i, merge Z d w (i,c) * merge Z d i (a,b)) =
    ∑ i, merge Z d w (a,i) * merge Z d i (b,c) := by
  rw [merge_left_total,merge_right_total,List.append_assoc]

theorem concat_assoc (a b c : Key Z d → ℝ) :
    concat (concat a b) c = concat a (concat b c) :=
  associative (merge Z d) merge_assoc a b c

open scoped Classical in
def one (Z : Type) (d : ℕ) : Key Z d → ℝ := fun w => if w = empty Z d then 1 else 0

theorem one_concat (a : Key Z d → ℝ) : concat (one Z d) a = a := by
  classical
  ext w
  simp [concat,mulVec,dotProduct,Fintype.sum_prod_type,tens,one,ite_mul,mul_ite,merge_left]

theorem concat_one (a : Key Z d → ℝ) : concat a (one Z d) = a := by
  classical
  ext w
  simp [concat,mulVec,dotProduct,Fintype.sum_prod_type,tens,one,ite_mul,mul_ite,merge_right]

end LogRank.Jet
