module

public import ARealIndex.SphereScaleLimits
public import ARealIndex.SphereScaleDeriv

@[expose] public section
namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric Filter Topology
noncomputable section
variable (d : Input ℝ)

theorem local_conditions_eventual (p : ℝ × ℝ)
    (hs : |p.1*p.2|<1) (hz : near d (p.1^3)) :
    ∀ᶠ q in 𝓝 p, |q.1*q.2|<1 ∧ near d (q.1^3) := by
  have hs' : ∀ᶠ q in 𝓝 p, |q.1*q.2|<1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const hs
  have hz' : ∀ᶠ q in 𝓝 p, |eta d*(q.1^3)^2|<1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const hz
  exact hs'.and hz'

theorem sphere_scaled_chain_U (htD : d.T≠0) (sg ep t y : ℝ)
    (hsg : sg^2=1) (hep : ep^2=1) (ht : t≠0)
    (hs : |t*y|<1) (hz : near d (t^3)) (hu : U d sg ep t y≠0) :
    radial (localF d sg ep) (t*y) (t^3)=t^3*radialScaled (scaledSphereU d sg ep) t y ∧
    dx (localF d sg ep) (t*y) (t^3)=t^2*dz (scaledSphereU d sg ep) t y := by
  have hcont := (U_smooth d sg ep (t,y) hs hz).continuousAt
  have hne : ∀ᶠ q in 𝓝 ((t,y):ℝ × ℝ), U d sg ep q.1 q.2≠0 :=
    hcont.eventually_ne hu
  have he : (fun q : ℝ × ℝ => localF d sg ep (q.1*q.2) (q.1^3)) =ᶠ[𝓝 ((t,y):ℝ × ℝ)]
      (fun q => q.1^3*scaledSphereU d sg ep q.1 q.2) := by
    filter_upwards [local_conditions_eventual d (t,y) hs hz,hne] with q hq hn
    exact scaledSphereU_eq d htD sg ep q.1 q.2 hsg hep hq.1 hq.2 hn
  exact scale_derivatives_at _ _ t y ht
    ((localF_smooth d sg ep (t*y,t^3) hs hz).differentiableAt (by norm_num))
    ((scaledSphereU_smooth d sg ep (t,y) hs hz hu).differentiableAt (by norm_num)) he

theorem sphere_scaled_chain_W (htD : d.T≠0) (sg ep t y : ℝ)
    (hsg : sg^2=1) (hep : ep^2=1) (ht : t≠0)
    (hs : |t*y|<1) (hz : near d (t^3)) (hw : W d sg ep t y≠0) :
    radial (localF d sg ep) (t*y) (t^3)=t^3*radialScaled (scaledSphereW d sg ep) t y ∧
    dx (localF d sg ep) (t*y) (t^3)=t^2*dz (scaledSphereW d sg ep) t y := by
  have hcont := (W_smooth d sg ep (t,y) hs hz).continuousAt
  have hne : ∀ᶠ q in 𝓝 ((t,y):ℝ × ℝ), W d sg ep q.1 q.2≠0 :=
    hcont.eventually_ne hw
  have he : (fun q : ℝ × ℝ => localF d sg ep (q.1*q.2) (q.1^3)) =ᶠ[𝓝 ((t,y):ℝ × ℝ)]
      (fun q => q.1^3*scaledSphereW d sg ep q.1 q.2) := by
    filter_upwards [local_conditions_eventual d (t,y) hs hz,hne] with q hq hn
    exact scaledSphereW_eq d htD sg ep q.1 q.2 hsg hep hq.1 hq.2 hn
  exact scale_derivatives_at _ _ t y ht
    ((localF_smooth d sg ep (t*y,t^3) hs hz).differentiableAt (by norm_num))
    ((scaledSphereW_smooth d sg ep (t,y) hs hz hw).differentiableAt (by norm_num)) he

end
end MultiplicationBudget.ARealIndex.Sphere
