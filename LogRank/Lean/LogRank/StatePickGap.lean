module

public import LogRank.StatePickOverlap

/-! A trace supporting inequality with squared distance between positive roots. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.StatePick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth
variable {t c e : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable {M N L : Matrix X X ℝ}
namespace View
variable (V : View M) (W : View N)

theorem first (f : X → ℝ) : ∑ i, ∑ j, V.joint W i j * f i = ∑ i, f i := by
  simp only [← Finset.sum_mul,row,one_mul]

theorem second (f : X → ℝ) : ∑ i, ∑ j, V.joint W i j * f j = ∑ j, f j := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,col,one_mul]

theorem gap (he : 0 < e) :
    mass (V.rt-W.rt) ≤ V.val - (M * W.price e).trace + N.trace + Fintype.card X * e := by
  have hx := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (root_log (V.nn i) (W.nn j) he)
      (show 0 ≤ V.joint W i j from sq_nonneg _)
  simp only [mul_add,mul_sub,show ∀ a b : ℝ, a*(2*b) = 2*(a*b) by intros; ring,
    sum_add_distrib,sum_sub_distrib,← Finset.mul_sum] at hx
  rw [mass_diff,V.rt_mass,W.rt_mass,W.rt_symm]
  have ht : (M*W.price e).trace =
      ∑ i, ∑ j, V.joint W i j * (V.d i * slope e (W.d j)) := by
    conv => lhs; arg 1; arg 1; rw [V.eq]
    exact V.pair W _ _
  rw [ht,rt,rt,V.pair W]
  rw [V.first W V.d,V.second W W.d,V.first W (fun i => V.d i * log (V.d i)),
    V.first W (fun _ => e),sum_const,card_univ,nsmul_eq_mul,V.sum_d,W.sum_d] at hx
  exact hx

theorem tangent (e : ℝ) : (M*V.price e).trace = V.val+M.trace := by
  have h : M * V.price e = rebuild V.O (fun i => V.d i * slope e (V.d i)) := by
    conv => lhs; arg 1; rw [V.eq]
    exact build_prod V.right _ _
  rw [h,rebuild,Matrix.trace_mul_comm,← Matrix.mul_assoc,V.right,Matrix.one_mul,
    ← V.sum_d,val,← sum_add_distrib]
  simp only [Matrix.trace,diag_apply,diagonal_apply_eq]
  refine sum_congr rfl fun i _ => ?_
  by_cases hz : V.d i = 0
  · simp [hz]
  simp only [slope,ite_eq_right hz]
  ring

end View

end LogRank.StatePick
