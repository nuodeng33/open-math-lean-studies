module

public import LogRank.SquareAdvRestrict

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

variable {I L K Z A : Type} [Fintype K] {d : ℕ}

/-- Contract the newly exposed index by a common matrix, retaining the auxiliary labels. -/
def bundle (G : Matrix K L ℝ) (D : Matrix A (K × I) ℝ) : Matrix A (L × I) ℝ :=
  Matrix.of fun a u => ∑ w, G w u.1 * D a (w,u.2)

theorem bundle_add (G : Matrix K L ℝ) (D D' : Matrix A (K × I) ℝ) :
    bundle G (D + D') = bundle G D + bundle G D' := by
  ext a u
  simp only [bundle,of_apply,Matrix.add_apply,mul_add,sum_add_distrib]

variable [Fintype Z]

theorem bundle_read (G : Matrix K L ℝ) (D : Matrix (Key Z d) (K × I) ℝ)
    (H : Matrix (Key Z d) L ℝ) (s : ℕ) (i : I) (l : L) (y : Tape L s) :
    read H ((bundle G D).col (l,i)) s y =
      ∑ w, G w l * read H (D.col (w,i)) s y := by
  simp only [read,dotProduct,col_apply,bundle,of_apply,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem read_advance (p : Matrix (Key Z d) I ℝ) (H : Matrix (Key (W Z d) d) L ℝ)
    (s : ℕ) (i : I) (l : L) (y : Tape L s) :
    read ((J Z d)ᵀ * H) (p.col i) (s+1) (Match.cons l y) =
      read H ((bundle ((J Z d)ᵀ * H) (J Z d * spread p)).col (l,i)) s y := by
  rw [read_step,bundle_read]
  refine sum_congr rfl fun w _ => congrArg (((J Z d)ᵀ * H) w l * ·) ?_
  rw [read_old,← spread_slice]
  rfl

variable [Fintype I] [Fintype L]

theorem measure_advance (p : Matrix (Key Z d) I ℝ) (H : Matrix (Key (W Z d) d) L ℝ)
    (s : ℕ) :
    measure ((J Z d)ᵀ * H) p (s+1) =
      measure H (bundle ((J Z d)ᵀ * H) (J Z d * spread p)) s := by
  rw [measure_entries,measure_entries,Fintype.sum_prod_type_right]
  refine sum_congr rfl fun i _ => ?_
  rw [Match.sum_cons]
  simp only [read_advance]

theorem measure_bundle (G : Matrix K L ℝ) (D : Matrix (Key Z d) (K × I) ℝ)
    (H : Matrix (Key Z d) L ℝ) (s : ℕ) (hG : Moment.Contractive G) :
    measure H (bundle G D) s ≤ measure H D s := by
  rw [measure_entries,measure_entries,Fintype.sum_prod_type_right,Fintype.sum_prod_type_right]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm,sum_comm (f := fun w y => read H (D.col (w,i)) s y ^ 2)]
  refine sum_le_sum fun y _ => ?_
  have h : en (Gᵀ *ᵥ fun w => read H (D.col (w,i)) s y) ≤
      en (fun w => read H (D.col (w,i)) s y) := hG.trans _
  rw [en_sum,en_sum] at h
  simp only [bundle_read]
  exact h

end LogRank.Square
