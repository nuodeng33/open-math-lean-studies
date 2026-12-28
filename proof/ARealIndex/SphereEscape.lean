module

public import ARealIndex.EscapeBoundAt
public import ARealIndex.SphereScaleLimits

@[expose] public section
namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric Filter Topology
noncomputable section
variable (d : Input ℝ)

def localBoundaryA (sg ep s : ℝ) :=
  (beta d 0)^3*(d.p*localW d sg ep s 0+d.q*localU d sg ep s 0-(d.p*d.q/2+d.T)*beta d 0*s)

theorem localBoundaryA_cont (sg ep : ℝ) : ContinuousAt (localBoundaryA d sg ep) 0 := by
  have hc : ContinuousAt (localCos ep) 0 := by unfold localCos; fun_prop
  have hu : ContinuousAt (fun s => localU d sg ep s 0) 0 := by unfold localU normU invU; fun_prop
  have hw : ContinuousAt (fun s => localW d sg ep s 0) 0 := by unfold localW normW invW; split <;> fun_prop
  unfold localBoundaryA
  fun_prop

theorem localBoundaryA_eq (ht : d.T≠0) (sg ep : ℝ) (hsg : sg^2=1) (hep : ep^2=1)
    (s : ℝ) (hs : |s|<1) :
    localF d sg ep s 0=s^3*localBoundaryA d sg ep s := by
  have hb := boundary_factored d sg hsg ht (localCos ep s,s) (localCos_circle ep s hep hs)
  unfold localF Input.homogeneous
  simp only [zero_mul,zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),add_zero]
  have h1 : d.quart (localU d sg ep s 0) (localW d sg ep s 0) (normL d s 0)=
      boundaryCircleVal d sg (localCos ep s,s) := rfl
  rw [h1,hb]
  unfold localBoundaryA normL localU localW
  ring

theorem zero_other_of_U (ht : d.T≠0) (sg ep : ℝ) (hsg : sg^2=1) (hep : ep^2=1)
    (hu : localU d sg ep 0 0≠0) : localW d sg ep 0 0=0 := by
  have H := local_conic d ht sg ep 0 0 hsg hep (by norm_num) (by simp [near])
  unfold Input.projective at H
  simp only [normL, mul_zero,add_zero,zero_pow (by decide : 2≠0),sub_zero] at H
  exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero (by norm_num) hu)

theorem zero_other_of_W (ht : d.T≠0) (sg ep : ℝ) (hsg : sg^2=1) (hep : ep^2=1)
    (hw : localW d sg ep 0 0≠0) : localU d sg ep 0 0=0 := by
  have H := local_conic d ht sg ep 0 0 hsg hep (by norm_num) (by simp [near])
  unfold Input.projective at H
  simp only [normL,mul_zero,add_zero,zero_pow (by decide : 2≠0),sub_zero] at H
  exact (mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_right hw)).resolve_left (by norm_num)

theorem sphere_escape_U (h : d.General) (sg ep : ℝ) (hsg : sg^2=1) (hep : ep^2=1)
    (hu : localU d sg ep 0 0≠0) :
    ∃ a B : ℝ, 0<a ∧ 0<B ∧ ∀ t y : ℝ, t≠0 → |t*y|<a → |t^3|<a →
      radial (localF d sg ep) (t*y) (t^3)=0 → |y|≤B := by
  have hn : localBoundaryA d sg ep 0≠0 := by
    have he : localBoundaryA d sg ep 0=coeffU d sg ep := by
      unfold localBoundaryA coeffU
      rw [zero_other_of_U d h.t sg ep hsg hep hu]
      ring
    rw [he]
    exact (coeffU_ne d h sg ep hu).1
  have hF : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => localF d sg ep p.1 p.2) (0,0) :=
    (localF_smooth d sg ep (0,0) (by norm_num) (by simp [near])).of_le (by norm_num)
  refine radial_escape_bound_at _ _ hF (localBoundaryA_cont d sg ep) hn ?_
  have he : ∀ᶠ s : ℝ in 𝓝 (0:ℝ), |s|<1 :=
    ContinuousAt.eventually_lt continuous_abs.continuousAt continuousAt_const (by norm_num)
  exact he.mono (fun s hs => localBoundaryA_eq d h.t sg ep hsg hep s hs)

theorem sphere_escape_W (h : d.General) (sg ep : ℝ) (hsg : sg^2=1) (hep : ep^2=1)
    (hw : localW d sg ep 0 0≠0) :
    ∃ a B : ℝ, 0<a ∧ 0<B ∧ ∀ t y : ℝ, t≠0 → |t*y|<a → |t^3|<a →
      radial (localF d sg ep) (t*y) (t^3)=0 → |y|≤B := by
  have hn : localBoundaryA d sg ep 0≠0 := by
    have he : localBoundaryA d sg ep 0=coeffW d sg ep := by
      unfold localBoundaryA coeffW
      rw [zero_other_of_W d h.t sg ep hsg hep hw]
      ring
    rw [he]
    exact (coeffW_ne d h sg ep hw).1
  have hF : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => localF d sg ep p.1 p.2) (0,0) :=
    (localF_smooth d sg ep (0,0) (by norm_num) (by simp [near])).of_le (by norm_num)
  refine radial_escape_bound_at _ _ hF (localBoundaryA_cont d sg ep) hn ?_
  have he : ∀ᶠ s : ℝ in 𝓝 (0:ℝ), |s|<1 :=
    ContinuousAt.eventually_lt continuous_abs.continuousAt continuousAt_const (by norm_num)
  exact he.mono (fun s hs => localBoundaryA_eq d h.t sg ep hsg hep s hs)

end
end MultiplicationBudget.ARealIndex.Sphere
