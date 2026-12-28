module

public import LogRank.JetSplitLaws

/-! A column sums its input over all splits, with exact evaluation after translation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable [Fintype Z]

theorem hits_sum (u v : List Z) (hu : u.length ≤ d) (hv : v.length ≤ d)
    (f : List Z → List Z → ℝ) :
    (∑ p : Key Z d × Key Z d, hits p.1.val p.2.val u v * f p.1.val p.2.val) = f u v := by
  classical
  let w : Key Z d × Key Z d := (⟨u,hu⟩,⟨v,hv⟩)
  rw [sum_eq_single_of_mem w (mem_univ w) (fun p _ hp => ?_)]
  · rw [show hits w.1.val w.2.val u v = 1 by exact ite_eq_left ⟨rfl,rfl⟩,one_mul]
  have he : ¬ (u = p.1.val ∧ v = p.2.val) := fun h =>
    hp (Prod.ext (Subtype.ext h.1.symm) (Subtype.ext h.2.symm))
  rw [hits,ite_eq_right he,zero_mul]

theorem cut_read (w : Key Z d) (f : List Z → List Z → ℝ) :
    (∑ p : Key Z d × Key Z d, cut Z d p w * f p.1.val p.2.val) = splitSum w.val f := by
  let h (p : Key Z d × Key Z d) (a b : List Z) :=
    hits p.1.val p.2.val a b * f p.1.val p.2.val
  have he : (∑ p, cut Z d p w * f p.1.val p.2.val) = ∑ p, splitSum w.val (h p) := by
    refine sum_congr rfl fun p _ => ?_
    rw [show cut Z d p w = splitSum w.val (hits p.1.val p.2.val) from rfl]
    exact (split_mul _ _ _).symm
  rw [he,← split_sum]
  apply split_congr
  intro a b hh
  have ht := w.property
  exact hits_sum a b (by omega : a.length ≤ d) (by omega) f

theorem cut_col (w : Key Z d) :
    ∑ p, cut Z d p w = (2:ℝ)^w.val.length := by
  simpa only [split_const,mul_one] using cut_read w (fun _ _ => 1)

theorem cut_col_bound (w : Key Z d) :
    ∑ p, cut Z d p w ≤ (2:ℝ)^d :=
  (cut_col w).trans_le (pow_le_pow_right₀ (by norm_num) w.property)

theorem cut_eval (z w : Z → ℝ) :
    (cut Z d)ᵀ *ᵥ tens (eval z) (eval w) = eval (z+w) := by
  funext a
  exact (cut_read a (fun i j => (i.map z).prod * (j.map w).prod)).trans
    (split_read_eval z w a.val)

theorem mix_comm (a b : Key Z d → ℝ) : mix a b = mix b a := by
  ext w
  simp only [mix,mulVec,dotProduct,Fintype.sum_prod_type,tens,transpose_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [cut_swap,mul_comm (a _)]

end LogRank.Jet
