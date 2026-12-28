import SurfaceCircles
namespace Chapter10.WeakJacobian.Paper.Pert.Cylinder
open Set Filter Topology
noncomputable section
abbrev C := ↥(circleSet 1)
def punctured (r : ℝ) : Set Slice3 := {x | radiusSq x = r^2 ∧ 0 < x 1 ^2 + x 2 ^2}
def rho (x : Slice3) : ℝ := Real.sqrt (x 1 ^ 2 + x 2 ^ 2)
def scale (r s : ℝ) : ℝ := r / Real.sqrt (1+s^2)
def forward (r : ℝ) (p : C×ℝ) : Slice3 :=
  scale r p.2 • ![p.2,p.1.val.1,p.1.val.2]
theorem unit (z : C) : z.val.1^2+z.val.2^2=1 := by
  have h := z.property
  change z.val.1^2+z.val.2^2=(1:ℝ)^2 at h
  simpa using h
theorem scale_pos {r : ℝ} (hr : 0<r) (s : ℝ) : 0<scale r s := by
  unfold scale
  positivity
theorem scale_sq {r : ℝ} (s : ℝ) : scale r s ^ 2 * (1+s^2)=r^2 := by
  have h : 0 < 1+s^2 := by positivity
  have d := Real.sq_sqrt h.le
  unfold scale
  rw [div_pow, d]
  field_simp
theorem forward_cross (r : ℝ) (p : C×ℝ) :
    forward r p 1 ^2 + forward r p 2 ^2 = scale r p.2 ^2 := by
  simp [forward,Pi.smul_apply]
  linear_combination scale r p.2 ^ 2 * unit p.1
theorem forward_mem (r : ℝ) (hr : 0<r) (p : C×ℝ) : forward r p ∈ punctured r := by
  refine ⟨?_,?_⟩
  · unfold radiusSq
    rw [Fin.sum_univ_three]
    rw [add_assoc,forward_cross]
    simp [forward,Pi.smul_apply]
    linear_combination scale_sq (r:=r) p.2
  · rw [forward_cross]
    exact sq_pos_of_pos (scale_pos hr p.2)
theorem rho_sq (x : Slice3) : rho x^2=x 1^2+x 2^2 := by
  unfold rho
  exact Real.sq_sqrt (by positivity)
theorem rho_pos {r : ℝ} (x : punctured r) : 0<rho x.val := Real.sqrt_pos.2 x.property.2
def backC {r : ℝ} (x : punctured r) : C :=
  ⟨(x.val 1 / rho x.val, x.val 2 / rho x.val), by
    change (x.val 1/rho x.val)^2+(x.val 2/rho x.val)^2=(1:ℝ)^2
    field_simp [(rho_pos x).ne']
    linear_combination -(rho_sq x.val)⟩
def backward {r : ℝ} (x : punctured r) : C×ℝ := (backC x,x.val 0/rho x.val)
theorem rho_forward (r : ℝ) (hr : 0<r) (p : C×ℝ) :
    rho (forward r p)=scale r p.2 := by
  rw [rho,forward_cross, Real.sqrt_sq_eq_abs,abs_of_pos (scale_pos hr _)]
theorem scale_backward (r : ℝ) (hr : 0<r) (x : punctured r) :
    scale r (backward x).2 = rho x.val := by
  have h := x.property.1
  unfold radiusSq at h
  rw [Fin.sum_univ_three] at h
  have hp := rho_pos x
  have eq : rho x.val ^2 * (1+(backward x).2^2)=r^2 := by
    simp only [backward, div_pow]
    rw [mul_add, mul_one, mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')]
    linarith [rho_sq x.val]
  have hsc := scale_sq (r:=r) (backward x).2
  have hh : scale r (backward x).2 ^2 = rho x.val ^2 := by
    apply mul_right_cancel₀ (show 1+(backward x).2^2 ≠ 0 by positivity)
    rw [hsc,eq]
  nlinarith [scale_pos hr (backward x).2]
theorem backward_forward (r : ℝ) (hr : 0<r) (p : C×ℝ) :
    backward (⟨forward r p,forward_mem r hr p⟩ : punctured r)=p := by
  have ne := (scale_pos hr p.2).ne'
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · change forward r p 1 / rho (forward r p) = _
      rw [rho_forward r hr p]
      simp [forward, Pi.smul_apply, ne]
    · change forward r p 2 / rho (forward r p) = _
      rw [rho_forward r hr p]
      simp [forward, Pi.smul_apply, ne]
  · change forward r p 0 / rho (forward r p) = _
    rw [rho_forward r hr p]
    simp [forward,Pi.smul_apply,ne]
theorem forward_backward (r : ℝ) (hr : 0<r) (x : punctured r) :
    forward r (backward x)=x.val := by
  have ne := (rho_pos x).ne'
  funext i
  unfold forward
  rw [scale_backward r hr x]
  fin_cases i <;> simp [backward,backC,Pi.smul_apply] <;> field_simp [ne]
theorem continuous_forward (r : ℝ) : Continuous (forward r) := by
  apply continuous_pi (fun i => ?_)
  fin_cases i <;> simp [forward, Pi.smul_apply, scale] <;> fun_prop (disch:=intro; positivity)
theorem continuous_backward (r : ℝ) : Continuous (backward (r:=r)) := by
  have cv (i:Fin 3) : Continuous (fun x : punctured r => x.val i) :=
    (continuous_apply i).comp continuous_subtypeVal
  have cr : Continuous (fun x : punctured r => rho x.val) := by
    unfold rho
    exact ((cv 1).pow 2 |>.add ((cv 2).pow 2)).sqrt
  have cd (i:Fin 3) : Continuous (fun x : punctured r => x.val i / rho x.val) :=
    (cv i).div cr (fun x => (rho_pos x).ne')
  exact ((cd 1).prodMk (cd 2)).subtype_mk _ |>.prodMk (cd 0)
def cylinderHomeomorph (r : ℝ) (hr : 0<r) : (C×ℝ) ≃ₜ punctured r :=
  ⟨⟨fun p=>⟨forward r p,forward_mem r hr p⟩,backward,
     backward_forward r hr,fun x=>Subtype.ext (forward_backward r hr x)⟩,
     (continuous_forward r).subtype_mk _,continuous_backward r⟩
#print axioms cylinderHomeomorph
end
end Chapter10.WeakJacobian.Paper.Pert.Cylinder
