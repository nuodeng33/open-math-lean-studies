module

public import StructureCompetition.Transition45.Critical

/-! The positive square root is real analytic at every positive real argument. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

theorem sqrt_analytic {r : ℝ} (hr : 0 < r) : AnalyticAt ℝ Real.sqrt r := by
  let F := fun z : ℝ × ℝ => z.2*z.2-z.1
  let u := Real.sqrt r
  have hp : 0 < u := Real.sqrt_pos.mpr hr
  have ha : AnalyticAt ℝ F (r,u) := (analyticAt_snd.mul analyticAt_snd).sub analyticAt_fst
  have h : vertical F (r,u) = u+u := by
    have hd := ((hasDerivAt_id' u).fun_mul (hasDerivAt_id' u)).sub_const r
    simpa only [one_mul,mul_one] using (vertical_deriv ha).unique hd
  have eq : F (r,u) = 0 := sub_eq_zero.mpr (by rw [←pow_two];exact Real.sq_sqrt hr.le)
  obtain ⟨s,hs,hb⟩ := analytic_branch ha (regular_iff.mpr (by rw [h];positivity)) eq
  apply hs.congr
  have hv : 0 < s r := hb.start.symm ▸ hp
  filter_upwards [hb.solves,hs.continuousAt.eventually (eventually_gt_nhds hv)] with q e pos
  have hs' : s q ^ 2 = q := by rw [pow_two];exact sub_eq_zero.mp e
  exact (Real.sqrt_sq pos.le).symm.trans (congrArg _ hs')

theorem choose_orientation {r : ℝ} (hr : r ≠ 0) :
    ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ 0 < d*r := by
  rcases lt_or_gt_of_ne hr with h|h
  · exact ⟨-1,Or.inr rfl,by simpa⟩
  exact ⟨1,Or.inl rfl,by simpa⟩

end
end StructureCompetition.Transition45
