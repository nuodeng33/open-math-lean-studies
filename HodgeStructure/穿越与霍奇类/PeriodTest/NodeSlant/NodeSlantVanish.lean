import NodeSlantPair

namespace NodeSlant
noncomputable section

open Function

variable {g r : ℕ}

theorem sum_rows (x : Tensor g r) :
    (∑ a, ∑ b, rowSum x a b) =
      ∑ w, ∑ i, ∑ j, raiseOne x i j w * raiseOne x j i w := by
  unfold rowSum raiseOne
  rw [sum_ijw]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp_rw [Finset.sum_mul_sum]
  exact sum_swap_two _

theorem rows_zero [NeZero g] (x : Tensor g r) (hx : Harmonic x)
    (h : ∀ i j, raiseSym x i j = 0) (a b : Fin r) : rowSum x a b = 0 := by
  have hs : (∑ i, ∑ j, rowSum x i j) ≤ 0 := by
    rw [sum_rows]
    refine Finset.sum_nonpos fun w _ => Finset.sum_nonpos fun i _ =>
      Finset.sum_nonpos fun j _ => ?_
    have eh : raiseOne x i j w + raiseOne x j i w = 0 := congrFun (h i j) w
    rw [eq_neg_of_add_eq_zero_left eh, neg_mul]
    exact neg_nonpos.mpr (mul_self_nonneg _)
  have hp (i : Fin r) : 0 ≤ ∑ j, rowSum x i j :=
    Finset.sum_nonneg fun j _ => rowSum_nonneg x hx i j
  have hz := le_antisymm hs (Finset.sum_nonneg fun i _ => hp i)
  have ha := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hp i).mp hz a (Finset.mem_univ _)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => rowSum_nonneg x hx a j).mp ha b
    (Finset.mem_univ _)


theorem vanish_at_f [NeZero g] (x : Tensor g r) (hx : Harmonic x)
    (h : ∀ i j, raiseSym x i j = 0) (w : Word g r) (a : Fin r) (i : Fin g)
    (hw : w a = f i) : x w = 0 := by
  let v := update w a (e i)
  have hm (z : Word g r) (k : Fin g) := Finset.sum_nonneg
    (s := Finset.univ) fun j _ => diag_term x a z k j
  have hn (z : Word g r) := Finset.sum_nonneg
    (s := Finset.univ) fun k _ => hm z k
  have hr := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hn z).mp
    (rows_zero x hx h a a) v (Finset.mem_univ _)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hm v k).mp
    hr i (Finset.mem_univ _)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => diag_term x a v i j).mp
    hi i (Finset.mem_univ _)
  have hrw : row x a i i v = x w := by simp [row, v, ← hw]
  rw [hrw] at hj
  exact (mul_self_eq_zero.mp hj)

end
end NodeSlant
