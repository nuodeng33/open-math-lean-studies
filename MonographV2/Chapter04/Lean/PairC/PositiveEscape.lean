module

public import PairC.ArcLimit
public import PairC.ArcExact

/-! PAIR-CHARTS. A positive solution parameter tends to infinity through nonzero residues. The zero-r case follows by a second closure. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

def tailGraph : Set (Data × ℝ) :=
  {z | ∃ b : ℝ, 0 < b ∧ z.2 = b⁻¹ ∧ z.1.1 4 ≠ 0 ∧ Cross z.1 b ∧
    Square z.1.1 (trial z.1.1 z.1.2.1 z.1.2.2 b)}

open Arc

lemma escape_positive {y : Data} (h : atInfinity y) (hr : r y ≠ 0) :
    (y,(0:ℝ)) ∈ closure tailGraph := by
  have hm := move_ct y
  have hp := P_ct y
  have hP : 0 < P y 0 := by rw [near_zero];norm_num
  have hQ : Q y 0 ≠ 0 := by rw [far_zero];norm_num
  have hD : Δ y 0 ≠ 0 := by rw [det_zero];norm_num
  have ht : ContinuousAt (fun t => t^2/P y t) 0 :=
    (continuousAt_id.pow _).div hp hP.ne'
  refine via_puncture (fun t => (move y t, t^2/P y t))
    (hm.prodMk ht) (by simp [move_zero y h hr]) ?_
  filter_upwards [at_nonzero,
    (hp.eventually (lt_mem_nhds hP)).filter_mono nhdsWithin_le_nhds,
    ((Q_ct y).eventually_ne hQ).filter_mono nhdsWithin_le_nhds,
    ((Δ_ct y).eventually_ne hD).filter_mono nhdsWithin_le_nhds] with t h₀ h₁ h₂ h₃
  refine ⟨param y t, div_pos h₁ (sq_pos_of_ne_zero h₀), ?_, ?_,good_cross y t h₀,
    root y t,exact_arc y h₀ h₃ h₂⟩
  · rw [param,inv_div]
  exact mul_ne_zero (neg_ne_zero.mpr hr) (pow_ne_zero _ h₀)

theorem atInfinity.positive {y : Data} (h : atInfinity y) :
    (y,(0:ℝ)) ∈ closure tailGraph := by
  by_cases hr : r y = 0
  · let F (t : ℝ) : Data :=
      (y.1,![y.2.1 0,y.2.1 1,y.2.1 2,t,y.2.1 4],y.2.2)
    have hc : Continuous F := by
      apply continuous_const.prodMk
      apply Continuous.prodMk _ continuous_const
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    have he : F 0 = y := by
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      unfold F
      ext i
      unfold r at hr
      fin_cases i <;> simp [hr]
    rw [← closure_closure]
    refine via_puncture (fun t => (F t,(0:ℝ))) (hc.prodMk continuous_const).continuousAt
      (Prod.ext he rfl) ?_
    filter_upwards [at_nonzero] with t ht
    exact escape_positive (y := F t) h ht
  exact escape_positive h hr

end
end MultiplicationBudget.PairC
