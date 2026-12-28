module

public import ARealIndexLocal.LocalWinding

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open AQuadric AQuadric.Input unitInterval Set Filter Topology
open MultiplicationBudget.AEndWinding
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

def scaledCircle (r : ℝ) (t : I) : ℝ × ℝ := r • circleVector t

theorem scaledCircle_ne (r : ℝ) (hr : 0 < r) (t : I) : scaledCircle r t ≠ 0 :=
  smul_ne_zero hr.ne' (circleVector_ne t)

theorem scaledCircle_norm (r : ℝ) (hr : 0 < r) (t : I) : ‖scaledCircle r t‖ ≤ r := by
  rw [scaledCircle,norm_smul,Real.norm_of_nonneg hr.le]
  simpa using mul_le_mul_of_nonneg_left (circleVector_norm_le_one t) hr.le

theorem scaledCircle_cont (r : ℝ) : Continuous (scaledCircle r) := by
  unfold scaledCircle
  exact (continuous_const : Continuous (fun _ : I => r)).smul circleVector_cont

theorem scaledCircle_closed (r : ℝ) : scaledCircle r 1=scaledCircle r 0 := by
  unfold scaledCircle
  rw [circleVector_closed]

theorem scaled_linear_winding (a b c d r : ℝ) (hr : 0<r) (hD : det2 a b c d≠0) :
    let v := fun t => lin2 a b c d (scaledCircle r t)
    ∃ (hc : Continuous v) (hn : ∀ t, v t≠0) (he : v 1=v 0),
      loopWinding (pairLoop v hc hn he) = (if 0<det2 a b c d then 1 else -1) := by
  let V : I × I → ℝ × ℝ := fun p => ((1-(p.1:ℝ))*r+(p.1:ℝ)) • linearVector a b c d p.2
  have hc : Continuous V := by
    exact ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul continuous_const |>.add (continuous_subtypeVal.comp continuous_fst)).smul ((linearVector_cont _ _ _ _).comp continuous_snd)
  have hn (p : I × I) : V p≠0 := by
    have hs : 0 < (1-(p.1:ℝ))*r+(p.1:ℝ) := by
      have h1 := p.1.property.1
      have h2 := p.1.property.2
      by_cases h3 : (p.1:ℝ)=0
      · rw [h3]; simpa
      · have h4 : 0 < (p.1:ℝ) := lt_of_le_of_ne h1 (Ne.symm h3)
        exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h2) hr.le) h4
    exact smul_ne_zero hs.ne' (linearVector_ne _ _ _ _ hD _)
  have he (s : I) : V (s,1)=V (s,0) := by
    change _ • linearVector a b c d 1 = _ • linearVector a b c d 0
    rw [linearVector_closed]
  let v := fun t => lin2 a b c d (scaledCircle r t)
  have hv : Continuous v := (lin2 a b c d).continuous.comp (scaledCircle_cont r)
  have hvn (t : I) : v t≠0 := by
    intro hh
    have H := inv2_left a b c d hD (scaledCircle r t)
    change lin2 a b c d (scaledCircle r t)=0 at hh
    rw [hh,map_zero] at H
    exact scaledCircle_ne r hr t H.symm
  have hve : v 1=v 0 := congrArg (lin2 a b c d) (scaledCircle_closed r)
  refine ⟨hv,hvn,hve,?_⟩
  have H := phase_homotopy V hc hn he v (linearVector a b c d) hv
    (linearVector_cont _ _ _ _) hvn (linearVector_ne _ _ _ _ hD) hve
    (linearVector_closed _ _ _ _) ?_ ?_
  · exact H.trans (linear_winding a b c d hD)
  · intro t
    change ((1-(0:ℝ))*r+0) • linearVector a b c d t = v t
    simp [v,linearVector,scaledCircle,map_smul]
  · intro t
    change ((1-(1:ℝ))*r+1) • linearVector a b c d t = linearVector a b c d t
    simp

end
end MultiplicationBudget.ARealIndexLocal
