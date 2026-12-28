module

public import AEndWinding.ActualEnd
public import ARealIndexFrame.SphereGradientBridge

@[expose] public section
namespace MultiplicationBudget.AEndWinding
open Set Filter Topology unitInterval
open MultiplicationBudget.AQuadric MultiplicationBudget.ARealIndex
open MultiplicationBudget.ARealIndex.Sphere
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩
set_option maxRecDepth 4096

def gradientA (d : Input ℝ) (sg R θ₀ r : ℝ) : ℝ :=
  (gradientDirection d sg R (θ₀+2*Real.pi*r)).1
def gradientB (d : Input ℝ) (sg R θ₀ r : ℝ) : ℝ :=
  (gradientDirection d sg R (θ₀+2*Real.pi*r)).2

theorem actual_gradient_winding (d : Input ℝ) (h : d.General) (sg : ℝ) (hsg : sg^2=1) :
    ∃ θ₀ R₀ : ℝ, 0<R₀ ∧ ∀ R>R₀,
      R>0 ∧ |eta d|<R^2 ∧
      ∃ hne : ∀ r, (gradientA d sg R θ₀ r,gradientB d sg R θ₀ r)≠(0,0),
      ∃ hA : Continuous (gradientA d sg R θ₀),
      ∃ hB : Continuous (gradientB d sg R θ₀),
      ∃ heA : gradientA d sg R θ₀ 1=gradientA d sg R θ₀ 0,
      ∃ heB : gradientB d sg R θ₀ 1=gradientB d sg R θ₀ 0,
        loopWinding (directionLoop (gradientA d sg R θ₀) (gradientB d sg R θ₀)
          hne hA hB heA heB) = -2 := by
  obtain ⟨θ₀,η,hη,H⟩ := sphere_positive_scaled_winding d h sg hsg
  let R₀ := max (1+|eta d|) (1/η)
  have hR₀ : 0<R₀ := lt_of_lt_of_le (by positivity : 0<1/η) (le_max_right _ _)
  refine ⟨θ₀,R₀,hR₀,?_⟩
  intro R hR
  have hRpos := hR₀.trans hR
  have hbig : |eta d|<R^2 := by
    have hh : 1+|eta d|<R := (le_max_left _ _).trans_lt hR
    nlinarith [abs_nonneg (eta d)]
  have hzpos : 0<1/R := one_div_pos.mpr hRpos
  have hzsmall : |1/R|<η := by
    rw [abs_of_pos hzpos]
    apply (div_lt_iff₀ hRpos).mpr
    have hh : 1/η<R := (le_max_right _ _).trans_lt hR
    nlinarith [(div_lt_iff₀ hη).mp hh]
  have hz := inverse_near d R hRpos hbig
  obtain ⟨hp,hq⟩ := circle_scale_pos d sg R hsg hRpos hbig
  obtain ⟨hne,hw⟩ := H (1/R) hzpos.ne' hzsmall hz (radialScale d sg R) (tangentScale d sg R) hp hq
  have eqA : gradientA d sg R θ₀ = fun r => radialScale d sg R*sphereA d sg (1/R) θ₀ r := by
    funext r
    exact congrArg Prod.fst (gradientDirection_eq d sg R (θ₀+2*Real.pi*r) hsg hRpos hbig)
  have eqB : gradientB d sg R θ₀ = fun r => tangentScale d sg R*sphereB d sg (1/R) θ₀ r := by
    funext r
    exact congrArg Prod.snd (gradientDirection_eq d sg R (θ₀+2*Real.pi*r) hsg hRpos hbig)
  refine ⟨hRpos,hbig,?_⟩
  rw [eqA,eqB]
  exact ⟨hne,_,_,_,_,hw⟩

end
end MultiplicationBudget.AEndWinding
