import NodeSlantWords

namespace NodeSlant
noncomputable section

open Function

variable {g r : ℕ}

def traceAt (x : Tensor g r) (a b : Fin r) (w : Word g r) : ℚ :=
  (∑ i, x (setTwo w a b (f i) (e i))) - ∑ i, x (setTwo w a b (e i) (f i))

theorem trace_row (x : Tensor g r) (hx : Harmonic x)
    {a b : Fin r} (h : a ≠ b) (w : Word g r) (u v : Fin g) (p : Fin r) :
    traceAt (row x p u v) a b w =
      (if p = b then x (setTwo w a b (f u) (f v)) else 0) -
      (if p = a then x (setTwo w a b (f v) (f u)) else 0) := by
  by_cases ha : p = a
  · subst p
    simp only [traceAt, row, setTwo, update_of_ne h, update_self]
    simp only [e, f, Prod.mk.injEq, Bool.true_eq_false, false_and, true_and, ite_false,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, h,
      update_comm h.symm, update_idem]
  by_cases hb : p = b
  · subst p
    simp [traceAt, row, setTwo, e, f, h.symm]
  · have hm (i j : Letter g) :
        update (setTwo w a b i j) p (f v) = setTwo (update w p (f v)) a b i j := by
      unfold setTwo
      rw [update_comm (Ne.symm hb), update_comm (Ne.symm ha)]
    have hv (i j : Letter g) : setTwo w a b i j p = w p := by simp [setTwo, ha, hb]
    simp only [traceAt, row, hm, hv, ha, hb, ite_false]
    split
    · rw [hx a b h (update w p (f v)), sub_self, sub_self]
    · simp


theorem trace_raiseOne (x : Tensor g r) (hx : Harmonic x)
    {a b : Fin r} (h : a ≠ b) (w : Word g r) (u v : Fin g) :
    traceAt (raiseOne x u v) a b w =
      x (setTwo w a b (f u) (f v)) - x (setTwo w a b (f v) (f u)) := by
  calc
    _ = ∑ p, traceAt (row x p u v) a b w := by
      unfold traceAt raiseOne
      rw [Finset.sum_sub_distrib, Finset.sum_comm]
      exact congrArg _ Finset.sum_comm
    _ = _ := by simp [trace_row x hx h, Finset.sum_sub_distrib]

theorem harmonic_raise (x : Tensor g r) (hx : Harmonic x) (u v : Fin g) :
    Harmonic (raiseSym x u v) := by
  intro a b h w
  have hh : traceAt (raiseSym x u v) a b w =
      traceAt (raiseOne x u v) a b w + traceAt (raiseOne x v u) a b w := by
    simp only [traceAt, raiseSym, Finset.sum_add_distrib]
    ring
  apply sub_eq_zero.mp
  change traceAt (raiseSym x u v) a b w = 0
  rw [hh, trace_raiseOne x hx h, trace_raiseOne x hx h]
  ring

end
end NodeSlant
