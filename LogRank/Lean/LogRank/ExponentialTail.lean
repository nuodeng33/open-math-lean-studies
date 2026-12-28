module

public import LogRank.DiagonalSuccess

/-! A finite truncation of the exponential kernel and a one-moment
bound on the omitted trace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


def truncExp (d : ℕ) (t : ℝ) := ∑ i ∈ range d, t^i/(i.factorial:ℝ)

theorem exp_series (t : ℝ) :
    HasSum (fun n : ℕ => t^n/(n.factorial:ℝ)) (Real.exp t) := by
  simpa only [div_eq_inv_mul,Real.exp_eq_exp_ℝ] using
    NormedSpace.expSeries_div_hasSum_exp t

theorem exp_first (t : ℝ) :
    HasSum (fun n : ℕ => (n:ℝ)*(t^n/(n.factorial:ℝ))) (t*Real.exp t) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one,Nat.cast_zero,zero_mul,sub_zero]
  have he (n : ℕ) : ((n+1:ℕ):ℝ)*(t^(n+1)/(((n+1).factorial:ℕ):ℝ)) =
      t * (t^n/(n.factorial:ℝ)) := by
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
    field_simp
  simp only [he]
  exact (exp_series t).mul_left t

theorem trunc_tail (ht : 0 ≤ t) (d : ℕ) :
    (d:ℝ)*(Real.exp t-truncExp d t) ≤ t*Real.exp t := by
  have he := ((hasSum_nat_add_iff' d).mpr (exp_series t)).mul_left (d:ℝ)
  have hf := (hasSum_nat_add_iff' d).mpr (exp_first t)
  have hs := hasSum_le (fun n => mul_le_mul_of_nonneg_right
    (show (d:ℝ) ≤ ↑(n+d) by norm_cast;omega)
    (show 0 ≤ t^(n+d)/(((n+d).factorial:ℕ):ℝ) by positivity)) he hf
  exact hs.trans (sub_le_self _ (sum_nonneg fun i _ => by positivity))

def truncForm (d : ℕ) (A : Matrix I I ℝ) := ∑ k ∈ range d, term A k

omit [Fintype I] in
theorem trunc_pos (ha : A.PosSemidef) (d : ℕ) : (truncForm d A).PosSemidef := by
  induction d with
  | zero => simpa only [truncForm,range_zero,sum_empty] using
      (PosSemidef.zero : PosSemidef (0 : Matrix I I ℝ))
  | succ d ih =>
    rw [truncForm,sum_range_succ]
    exact ih.add (term_psd ha d)

omit [Fintype I] in
theorem trunc_entry (d : ℕ) (A : Matrix I I ℝ) (i j : I) :
    truncForm d A i j = truncExp d (A i j) := by
  simp only [truncForm,truncExp,Matrix.sum_apply,term,Matrix.smul_apply,smul_eq_mul,
    Matrix.map_apply,div_eq_inv_mul]

theorem trunc_diff (ha : A.PosSemidef) (d : ℕ) :
    (A.map Real.exp - truncForm d A).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr
    ⟨(exp_pos ha).isHermitian.sub (trunc_pos ha d).isHermitian,fun v => ?_⟩
  rw [star_trivial,sub_mulVec,dotProduct_sub,sub_nonneg,truncForm,
    Matrix.sum_mulVec,dotProduct_sum]
  exact ((exp_form A v).summable.sum_le_tsum _ fun k _ => form_pos (term_psd ha k) v).trans_eq
    (exp_form A v).tsum_eq

end LogRank.Angle
