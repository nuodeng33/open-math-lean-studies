module

public import LogRank.GapLeading

/-! Read one coefficient at the two prescribed stages. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Gap

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square

theorem shared_atom (H : Op Bool 2) (o : W) :
    shared H o (atom true,atom true) = H (doubleWord true) o := by
  rw [shared_entry,show present (atom true) = 1 by simp [present,atom,empty],one_mul,mul_one]
  have hh : (atom true).val.length+(atom true).val.length ≤ 2 := by decide
  have h := merge_read (atom true) (atom true) hh (H.col o)
  symm
  refine (show H (doubleWord true) o = H.col o (Jet.append (atom true) (atom true) hh)
    from rfl).trans ?_
  rw [← h]
  simp only [Matrix.mul_apply,transpose_apply,col_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

def hit (l : ℕ) : ℝ :=
    Exchange.pair (vector l) 0 l (atom true) (atom true) (doubleWord false)

theorem hit_formula (l : ℕ) :
    hit l = (Real.sqrt 3)⁻¹ *
      (stage (vector l) 0 (doubleWord true) (doubleWord false) * (4/5)) := by
  rw [hit,Exchange.pair,zero_add,formula]
  congr 1
  rw [sum_eq_single (atom true)]
  · have hr := residual_column l (atom true)
    rw [Matrix.sub_apply,Matrix.one_apply,ite_eq_left rfl,ite_eq_left rfl] at hr
    let : DecidableEq Bool := fun _ _ => Classical.propDecidable _
    rw [shared_atom,Matrix.sub_apply,Matrix.one_apply,ite_eq_left rfl,hr]
  · intro a _ ha
    have hr := residual_column l a
    rw [Matrix.sub_apply,Matrix.one_apply,ite_eq_right ha,ite_eq_right ha] at hr
    let : DecidableEq Bool := fun _ _ => Classical.propDecidable _
    rw [Matrix.sub_apply,Matrix.one_apply,ite_eq_right ha,hr,mul_zero]
  exact fun hn => False.elim (hn (mem_univ _))

end LogRank.Gap
