module

public import ARealIndex.SphereAxial

@[expose] public section
namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric
noncomputable section
variable (d : Input ℝ)

def boundaryCircleVal (sg : ℝ) (v : ℝ × ℝ) :=
  d.quart (normU d sg v.1 0) (normW d sg v.1 0) (normL d v.2 0)

theorem boundary_conic (sg : ℝ) (hsg : sg^2=1) (ht : d.T≠0)
    (v : ℝ × ℝ) (hv : v.1^2+v.2^2=1) :
    2*normU d sg v.1 0 * normW d sg v.1 0 = d.T * (normL d v.2 0)^2 := by
  have h := normalized_conic d ht sg v.1 v.2 0 hsg hv (by simp [near])
  unfold Input.projective at h
  simpa using sub_eq_zero.mp (by simpa using h :
    2*normU d sg v.1 0*normW d sg v.1 0-d.T*(normL d v.2 0)^2=0)

theorem boundary_factored (sg : ℝ) (hsg : sg^2=1) (ht : d.T≠0)
    (v : ℝ × ℝ) (hv : v.1^2+v.2^2=1) :
    boundaryCircleVal d sg v =
      (normL d v.2 0)^3*
        (d.p*normW d sg v.1 0+d.q*normU d sg v.1 0-
          (d.p*d.q/2+d.T)*normL d v.2 0) := by
  have hc := boundary_conic d sg hsg ht v hv
  unfold boundaryCircleVal Input.quart
  linear_combination -(normL d v.2 0)^2*hc

theorem beta_zero_pos (ht : d.T≠0) : 0<beta d 0 := by
  unfold beta beta0
  apply div_pos
  · norm_num
  · exact Real.sqrt_pos.2 (abs_pos.mpr ht)

theorem boundary_l_zero (ht : d.T≠0) (s : ℝ) :
    normL d s 0=0 ↔ s=0 := by
  simp only [normL,mul_zero,add_zero,mul_eq_zero]
  exact or_iff_right (beta_zero_pos d ht).ne'

theorem boundary_root_split (sg : ℝ) (hsg : sg^2=1) (ht : d.T≠0)
    (v : ℝ × ℝ) (hv : v.1^2+v.2^2=1) :
    boundaryCircleVal d sg v=0 ↔
      v.2=0 ∨ d.p*normW d sg v.1 0+d.q*normU d sg v.1 0=
        (d.p*d.q/2+d.T)*normL d v.2 0 := by
  rw [boundary_factored d sg hsg ht v hv,mul_eq_zero,pow_eq_zero_iff (by decide : 3≠0),
    boundary_l_zero d ht,sub_eq_zero]

theorem simple_boundary_ratio (h : d.General) (u w l : ℝ)
    (hc : 2*u*w=d.T*l^2) (hl : l≠0)
    (hz : d.p*w+d.q*u=(d.p*d.q/2+d.T)*l) :
    w≠0 ∧ (l/w=d.p/d.T ∨ l/w=2/d.q) := by
  have hw : w≠0 := by
    intro H
    rw [H,mul_zero] at hc
    exact (mul_ne_zero h.t (pow_ne_zero 2 hl)) hc.symm
  have hfactor : (d.T*l-d.p*w)*(d.q*l-2*w)=0 := by
    linear_combination 2*w*hz-d.q*hc
  refine ⟨hw,?_⟩
  rcases mul_eq_zero.mp hfactor with ha|hb
  · left
    field_simp [hw,h.t]
    linarith
  · right
    field_simp [hw,h.q]
    linarith

end
end MultiplicationBudget.ARealIndex.Sphere
