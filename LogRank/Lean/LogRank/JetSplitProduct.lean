module

public import LogRank.JetCoassociative

/-! Splitting a concatenation amounts to concatenating the two independent splits. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

abbrev Duo (Z : Type) (d : ℕ) := Key Z d × Key Z d

def pairMerge (Z : Type) (d : ℕ) : Matrix (Duo Z d) (Duo Z d × Duo Z d) ℝ :=
  Matrix.of fun w p => merge Z d w.1 (p.1.1,p.2.1) * merge Z d w.2 (p.1.2,p.2.2)

variable [Fintype Z]

theorem split_append_read (a b : Key Z d) (f : List Z → List Z → ℝ) :
    splitSum (a.val ++ b.val) f =
    ∑ p : Duo Z d, cut Z d p a *
      (∑ q : Duo Z d, cut Z d q b * f (p.1.val ++ q.1.val) (p.2.val ++ q.2.val)) := by
  rw [split_append,← cut_read a
    (fun x y => splitSum b.val (fun m n => f (x ++ m) (y ++ n)))]
  refine sum_congr rfl fun p _ => congrArg (cut Z d p a * ·) ?_
  exact (cut_read b (fun m n => f (p.1.val ++ m) (p.2.val ++ n))).symm

theorem cut_append (a b x y : Key Z d) (h : a.val.length + b.val.length ≤ d) :
    cut Z d (x,y) (append a b h) =
    ∑ p : Duo Z d, ∑ q : Duo Z d,
      (merge Z d x (p.1,q.1) * merge Z d y (p.2,q.2)) * (cut Z d p a * cut Z d q b) := by
  change splitSum (a.val ++ b.val) (hits x.val y.val) = _
  rw [split_append_read]
  refine sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun q _ => ?_
  have he : hits x.val y.val (p.1.val ++ q.1.val) (p.2.val ++ q.2.val) =
      merge Z d x (p.1,q.1) * merge Z d y (p.2,q.2) := by
    simp only [hits,merge,of_apply]
    split_ifs <;> grind
  rw [he]
  ring

theorem cut_merge (a b : Key Z d) (h : a.val.length + b.val.length ≤ d) :
    cut Z d *ᵥ (merge Z d).col (a,b) =
      pairMerge Z d *ᵥ tens ((cut Z d).col a) ((cut Z d).col b) := by
  funext ⟨x,y⟩
  change cut Z d (x,y) ⬝ᵥ (merge Z d).col (a,b) = _
  rw [dotProduct_comm]
  change (∑ w, merge Z d w (a,b) * cut Z d (x,y) w) = _
  rw [merge_read a b h (cut Z d (x,y)),cut_append a b x y h]
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,pairMerge,of_apply,tens,col_apply]

end LogRank.Jet
