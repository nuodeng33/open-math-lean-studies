module

public import ARealIndexFrame.SphereSeam
public import ARealIndex.SimpleCrossingAt
public import ARealIndex.SphereRadial

@[expose] public section
namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric Filter Topology Set
noncomputable section
variable (d : Input ℝ)

theorem sphereF_zero_factor (h : d.General) (sg θ : ℝ) (hsg : sg^2=1) :
    sphereF d sg θ 0=(beta d 0*Real.sin θ)^3*
      (lineA d sg+lineB d*Real.cos θ+lineC d*Real.sin θ) := by
  have hv : (circlePoint θ).1^2+(circlePoint θ).2^2=1 := by unfold circlePoint; linarith [Real.sin_sq_add_cos_sq θ]
  have H := boundary_factored d sg hsg h.t (circlePoint θ) hv
  have he : sphereF d sg θ 0=boundaryCircleVal d sg (circlePoint θ) := by
    unfold sphereF boundaryCircleVal circlePoint Input.homogeneous
    simp
  rw [he,H,line_expr d sg (circlePoint θ)]
  unfold circlePoint normL
  simp

theorem simple_angle_deriv (h : d.General) (sg θ : ℝ) (hsg : sg^2=1)
    (hl : lineA d sg+lineB d*Real.cos θ+lineC d*Real.sin θ=0) :
    dx (sphereF d sg) θ 0 =
      (beta d 0*Real.sin θ)^3*(-lineB d*Real.sin θ+lineC d*Real.cos θ) := by
  unfold dx
  rw [show (fun θ => sphereF d sg θ 0) =
      (fun θ => (beta d 0*Real.sin θ)^3*(lineA d sg+lineB d*Real.cos θ+lineC d*Real.sin θ))
        from funext fun θ => sphereF_zero_factor d h sg θ hsg]
  have h1 := ((Real.hasDerivAt_sin θ).const_mul (beta d 0)).pow 3
  have h2 := (((Real.hasDerivAt_cos θ).const_mul (lineB d)).const_add (lineA d sg)).add
    ((Real.hasDerivAt_sin θ).const_mul (lineC d))
  have H := (h1.mul h2).deriv
  change deriv (fun θ : ℝ => (beta d 0 * Real.sin θ)^3*(lineA d sg+lineB d*Real.cos θ+lineC d*Real.sin θ)) θ =
      3*(beta d 0*Real.sin θ)^2*(beta d 0*Real.cos θ)*(lineA d sg+lineB d*Real.cos θ+lineC d*Real.sin θ)+
      (beta d 0*Real.sin θ)^3*(lineB d * -Real.sin θ+lineC d*Real.cos θ) at H
  rw [H,hl,mul_zero,zero_add]
  ring

theorem simple_angle_deriv_ne (h : d.General) (sg θ : ℝ) (hsg : sg^2=1)
    (hl : lineA d sg+lineB d*Real.cos θ+lineC d*Real.sin θ=0) :
    dx (sphereF d sg) θ 0≠0 := by
  have hv : (circlePoint θ).1^2+(circlePoint θ).2^2=1 := by unfold circlePoint; linarith [Real.sin_sq_add_cos_sq θ]
  have hl' : lineA d sg+lineB d*(circlePoint θ).1+lineC d*(circlePoint θ).2=0 := hl
  have hsin : Real.sin θ≠0 := chord_nonaxis d h sg hsg (circlePoint θ) hv hl'
  have hsl := chord_slope_ne (lineA d sg) (lineB d) (lineC d) (line_gap_pos d h sg hsg) (circlePoint θ) hv hl'
  rw [simple_angle_deriv d h sg θ hsg hl]
  exact mul_ne_zero (pow_ne_zero 3 (mul_ne_zero (beta_zero_pos d h.t).ne' hsin)) hsl

theorem simple_radial_deriv (sg θ : ℝ) :
    dx (radial (sphereF d sg)) θ 0=4*dx (sphereF d sg) θ 0 := by
  unfold dx
  rw [show (fun u => radial (sphereF d sg) u 0)=(fun u => 4*sphereF d sg u 0) by
    funext u; simp [radial],deriv_const_mul_field]

theorem simple_window (h : d.General) (sg θ r₀ : ℝ) (hsg : sg^2=1)
    (hr₀ : 0<r₀) (hl : lineA d sg+lineB d*Real.cos θ+lineC d*Real.sin θ=0) :
    ∃ ε δ : ℝ, 0<ε ∧ ε<r₀ ∧ 0<δ ∧ ∀ z, |z|<δ →
      (∃! a : ℝ, a∈Ioo (θ-ε) (θ+ε) ∧ radial (sphereF d sg) a z=0) ∧
      ∀ a∈Ioo (θ-ε) (θ+ε), 0<dx (radial (sphereF d sg)) a z * dx (sphereF d sg) a z := by
  let H : ℝ → ℝ → ℝ := fun z a => radial (sphereF d sg) a z
  let J : ℝ → ℝ → ℝ := fun z a => dx (sphereF d sg) a z
  let c := dx (sphereF d sg) θ 0
  have hc : c≠0 := simple_angle_deriv_ne d h sg θ hsg hl
  have hH (a : ℝ) : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => H p.1 p.2) (0,a) :=
    by
      have hP : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (p.2,p.1)) (0,a) := by fun_prop
      exact (smooth_radial_at (sphereF d sg) (a,0) (sphereF_smooth d sg (a,0) (by simp [near]))).comp (f:=fun p : ℝ × ℝ => (p.2,p.1)) (0,a) hP
  have hJ (a : ℝ) : ContinuousAt (fun p : ℝ × ℝ => J p.1 p.2) (0,a) :=
    by
      have hP : ContinuousAt (fun p : ℝ × ℝ => (p.2,p.1)) (0,a) := by fun_prop
      exact ((smooth_partials_at (sphereF d sg) (a,0) (sphereF_smooth d sg (a,0) (by simp [near]))).1.continuousAt).comp
        (f:=fun p : ℝ × ℝ => (p.2,p.1)) (x:=(0,a)) hP
  have hz : H 0 θ=0 := by
    unfold H radial
    rw [sphereF_zero_factor d h sg θ hsg,hl,mul_zero]
    ring
  have hd : 0<c*dz H 0 θ := by
    change 0<c*dx (radial (sphereF d sg)) θ 0
    rw [simple_radial_deriv]
    change 0<c*(4*c)
    nlinarith [sq_pos_of_ne_zero hc]
  have hj : 0<c*J 0 θ := by
    change 0<c*c
    exact mul_self_pos.mpr hc
  obtain ⟨ε,δ,hε,hεR,hδ,HH⟩ := local_simple_at H J c θ r₀ hc hr₀ hH hJ hz hd hj
  refine ⟨ε,δ,hε,hεR,hδ,?_⟩
  intro z hz'
  obtain ⟨hroot,hcross⟩ := HH z hz'
  refine ⟨hroot,?_⟩
  intro a ha
  obtain ⟨hA,hB⟩ := hcross a ha
  change 0<c*dx (radial (sphereF d sg)) a z at hA
  change 0<c*dx (sphereF d sg) a z at hB
  have hp := mul_pos hA hB
  have hcc : 0<c^2 := sq_pos_of_ne_zero hc
  have he : (c*dx (radial (sphereF d sg)) a z)*(c*dx (sphereF d sg) a z)=
      c^2*(dx (radial (sphereF d sg)) a z*dx (sphereF d sg) a z) := by ring
  rw [he] at hp
  exact (mul_pos_iff_of_pos_left hcc).mp hp

end
end MultiplicationBudget.ARealIndex.Sphere
