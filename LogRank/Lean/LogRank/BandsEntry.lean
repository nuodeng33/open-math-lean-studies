module

public import LogRank.BandsLeading

/-! One occupied letter sees all the separate costs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bands

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square


theorem normalized_entry (H P : Op V 3) (j i o : Key V 3) :
    normalized H P j i o =
      1/2 * ∑ a, shared H o (a,j) * ((1-P) a i) := by
  simp only [normalized,Matrix.smul_apply,slices,of_apply,smul_eq_mul,Exchange.link,
    Matrix.mul_apply,Fintype.sum_prod_type]
  rw [show ((3:ℕ):ℝ) + 1 = 2^2 by norm_num, Real.sqrt_sq (by norm_num),one_div]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  change (∑ b, shared H o (a,b) * (((1-P) a i) * (1 : Op V 3) b j)) = _
  simp [Matrix.one_apply,mul_ite]

theorem share_single (H : Op V 3) (o : Key V 3) (x y : V) :
    shared H o (single x,single y) = H (two x y) o := by
  have hs (t : V) : present (single t) = 1 := by simp [present,single,empty]
  rw [shared_entry,hs,hs,one_mul,mul_one]
  have h : (single x).val.length + (single y).val.length ≤ 3 := by simp
  symm
  refine (show H (two x y) o = H.col o (Jet.append _ _ h) from rfl).trans ?_
  rw [← merge_read (single x) (single y) h (H.col o)]
  simp only [Matrix.mul_apply,transpose_apply,col_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

def entry (i : ℕ) (l : A → ℕ) (a : A) :=
  Exchange.pair (witness i l) i (l a) (single none) (minKey a) (major a)

theorem entry_eq (i : ℕ) (l : A → ℕ) (a : A) :
    entry i l a = stage (witness i l) i (minor a) (major a) / 3 := by
  rw [entry,Exchange.pair,normalized_entry]
  rw [sum_eq_single (minKey a)]
  · have hr := residual i l a (minKey a)
    rw [Matrix.sub_apply,Matrix.one_apply,ite_eq_left rfl,ite_eq_left rfl] at hr
    let : DecidableEq (Letter A) := fun _ _ => Classical.propDecidable _
    rw [Matrix.sub_apply,Matrix.one_apply,ite_eq_left rfl,hr,minKey,share_single,minor]
    ring
  · intro w _ hw
    have hr := residual i l a w
    rw [Matrix.sub_apply,Matrix.one_apply,ite_eq_right hw,ite_eq_right hw] at hr
    let : DecidableEq (Letter A) := fun _ _ => Classical.propDecidable _
    rw [Matrix.sub_apply,Matrix.one_apply,ite_eq_right hw,hr,mul_zero]
  exact fun hn => False.elim (hn (mem_univ _))

theorem entry_sq (i : ℕ) (l : A → ℕ) (a : A) :
    (256:ℝ)⁻¹ ^ l a / 576 ≤ entry i l a ^ 2 := by
  rw [entry_eq,← Gap.inv_amp]
  have h := entry_lower i l a
  have hh := amp_pos (l a)
  have he := pow_le_pow_left₀ (by positivity) h 2
  linarith only [he]

end LogRank.Bands
