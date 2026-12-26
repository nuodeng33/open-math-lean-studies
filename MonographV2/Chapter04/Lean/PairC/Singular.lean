module

public import PairC.Curve

/-! PAIR-CHARTS. Arbitrary remaining rows survive at the singular prefix, including a vanishing leading row. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

lemma first_positive {p : Base} {K : Six} (h : p 4 = 0) (hu : p 2 = 0) (hv : p 3 = 0)
    (hk : 0 < K 0) : (p,K) ∈ closure squareGraph := by
  let a := Real.sqrt (K 0)
  have ha : a ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  let c := K 1/(2*a)
  let f := K 2/(2*a)
  let u (t : ℝ) := 2*t*c+2*a*t*p 5-t^2*K 3
  let v (t : ℝ) := 2*t*f+2*a*t*p 6-t^2*K 4
  let w (t : ℝ) := 2*t^2*c*f+2*a*t*p 7-t^2*K 5
  let P (t : ℝ) : Base := ![p 0,p 1,u t,v t,w t,p 5,p 6,p 7]
  refine sq_curve P (fun _ => K) ?_ continuous_const ?_ rfl ?_
  · apply continuous_pi
    intro i
    fin_cases i <;> simp [P,u,v,w] <;> fun_prop
  · ext i
    fin_cases i <;> simp [P,u,v,w,h,hu,hv]
  intro t ht
  refine (square_rows ..).mpr ⟨a,t⁻¹,c,f,Real.sq_sqrt hk.le,?_,?_,?_,?_,?_⟩
  · unfold c;field_simp
  · unfold f;field_simp
  all_goals
    simp [P,u,v,w]
    field_simp
    ring

theorem Singular.realize {p : Base} {K : Six} (hs : Singular p K) :
    (p,K) ∈ closure squareGraph := by
  let Y (t : ℝ) : Six := ![K 0+t^2,K 1,K 2,K 3,K 4,K 5]
  have he : Y 0 = K := by ext i;fin_cases i <;> simp [Y]
  have hy : Continuous Y := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [Y] <;> fun_prop
  rw [← closure_closure]
  refine via_puncture (fun t => (p,Y t)) (continuous_const.prodMk hy).continuousAt
    (Prod.ext rfl he) ?_
  obtain ⟨h,hu,hv,hk⟩ := hs
  filter_upwards [at_nonzero] with t ht
  exact first_positive (K := Y t) h hu hv (add_pos_of_nonneg_of_pos hk (sq_pos_of_ne_zero ht))

end
end MultiplicationBudget.PairC
