module

public import TR03.ReweightProject
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Positive scaling of one coordinate of all maximal principal minors.
The normalized matrix is again a real projection of the same trace. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Sq ι} {s : ℝ}

namespace Reweight

theorem scale_minor (B : Sq ι) (i : ι) (hs : 0 < s) (S : Finset ι) :
    minor (diagonal (scale i s) * B * diagonal (scale i s)) S =
      (if i ∈ S then s else 1) * minor B S := by
  let w (u : S) := scale i s u.val
  have hB : principal (diagonal (scale i s) * B * diagonal (scale i s)) S =
      diagonal w * principal B S * diagonal w := by
    ext j k
    simp only [principal,submatrix_apply,mul_diagonal,diagonal_mul,w]
  have hd : (diagonal w).det = if i ∈ S then Real.sqrt s else 1 := by
    rw [det_diagonal]
    refine (prod_finset_coe (scale i s) S).trans ?_
    simp [scale]
  rw [minor,hB,det_mul,det_mul,hd,mul_right_comm,minor]
  split
  · rw [Real.mul_self_sqrt hs.le]
  rw [mul_one]

omit [DecidableEq ι] in
theorem denominator_pos (hp : Projection P) (i : ι) (hs : 0 < s) :
    0 < 1+(s-1)*P i i := by
  have hx : P i i * P i i ≤ P i i := by
    calc
      _ ≤ P i ⬝ᵥ P i := single_le_sum (f := fun j => P i j * P i j)
        (fun j _ => mul_self_nonneg _) (mem_univ i)
      _ = _ := hp.row_sq i
  have hu : P i i ≤ 1 := by linarith only [hx,sq_nonneg (P i i-1)]
  rcases (hp.diag_nn i).eq_or_lt with he | he
  · rw [← he,mul_zero,add_zero]
    exact one_pos
  linarith only [hu,mul_pos hs he]

end Reweight

/-- Every maximal principal minor containing i is multiplied by s,
apart from a positive scalar common to all maximal principal minors. -/
theorem reweight (hp : Projection P) (i : ι) (hs : 0 < s) {d : ℕ} (ht : P.trace = d) :
    ∃ Q : Sq ι, Projection Q ∧ Q.trace = d ∧ ∃ c : ℝ, 0 < c ∧
      ∀ S : Finset ι, S.card = d →
        minor Q S = c * (if i ∈ S then s else 1) * minor P S := by
  let a := (s-1)/(1+(s-1)*P i i)
  have hz := Reweight.denominator_pos hp i hs
  have ha : a * (1+(s-1)*P i i) = s-1 := div_mul_cancel₀ _ hz.ne'
  have hc : 0 < 1-a*P i i := by
    apply pos_of_mul_pos_left _ hz.le
    linarith only [congrArg (fun r : ℝ => P i i * r) ha]
  obtain ⟨hQ,hT⟩ := Reweight.correction hp i hs ha
  refine ⟨_,hQ,hT.trans ht,1-a*P i i,hc,?_⟩
  intro S hS
  rw [Reweight.scale_minor _ i hs,Reweight.minor_change hp i a S (by rw [ht,hS])]
  ring

end TR03
