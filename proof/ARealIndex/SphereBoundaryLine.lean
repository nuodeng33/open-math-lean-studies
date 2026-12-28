module

public import ARealIndex.SphereCircleLine

@[expose] public section
namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric
noncomputable section
variable (d : Input ℝ)

theorem sqrt_half_ratio : Real.sqrt (1/2:ℝ)/Real.sqrt 2=1/2 := by
  have h1 := Real.sq_sqrt (show 0≤(1/2:ℝ) by norm_num)
  have h2 := sqrt_two_sq
  have hpos : 0<Real.sqrt (1/2:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs : 0<Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  apply (div_eq_iff hs.ne').mpr
  nlinarith [sq_nonneg (2*Real.sqrt (1/2:ℝ)-Real.sqrt 2),
    mul_pos hpos hs]

theorem alpha_zero : alpha d 0=Real.sqrt (1/2) := by simp [alpha]
theorem beta0_zero : beta0 d 0=Real.sqrt (1/2) := by simp [beta0]

theorem normU_zero (sg c : ℝ) : normU d sg c 0=(sg+c)/2 := by
  unfold normU invU
  rw [alpha_zero,beta0_zero]
  calc
    _ = (sg+c)*(Real.sqrt (1/2)/Real.sqrt 2) := by ring
    _ = _ := by rw [sqrt_half_ratio]; ring

theorem normW_zero (sg c : ℝ) :
    normW d sg c 0=if 0<d.T then (sg-c)/2 else (c-sg)/2 := by
  unfold normW invW
  rw [alpha_zero,beta0_zero]
  split
  · calc
      _ = (sg-c)*(Real.sqrt (1/2)/Real.sqrt 2) := by ring
      _ = _ := by rw [sqrt_half_ratio]; ring
  · calc
      _ = (c-sg)*(Real.sqrt (1/2)/Real.sqrt 2) := by ring
      _ = _ := by rw [sqrt_half_ratio]; ring

theorem beta_zero_sq (ht : d.T≠0) : (beta d 0)^2=1/(2*|d.T|) := by
  unfold beta
  rw [beta0_zero,div_pow,Real.sq_sqrt (by norm_num : 0≤(1/2:ℝ)),Real.sq_sqrt (abs_nonneg d.T)]
  field_simp [abs_ne_zero.mpr ht]

def lineA (sg : ℝ) := sg*(if 0<d.T then d.p+d.q else d.q-d.p)/2
def lineB := (if 0<d.T then d.q-d.p else d.p+d.q)/2
def lineC := -(d.p*d.q/2+d.T)*beta d 0

theorem line_expr (sg : ℝ) (v : ℝ × ℝ) :
    d.p*normW d sg v.1 0+d.q*normU d sg v.1 0-(d.p*d.q/2+d.T)*normL d v.2 0 =
      lineA d sg+lineB d*v.1+lineC d*v.2 := by
  rw [normU_zero,normW_zero]
  unfold lineA lineB lineC normL
  split <;> ring

theorem line_gap (sg : ℝ) (hsg : sg^2=1) (ht : d.T≠0) :
    lineB d^2+lineC d^2-lineA d sg^2=(d.p*d.q-2*d.T)^2/(8*|d.T|) := by
  unfold lineA lineB lineC
  simp only [div_pow,mul_pow,hsg,one_mul,beta_zero_sq d ht]
  by_cases hT : 0<d.T
  · rw [ite_eq_left hT,ite_eq_left hT,abs_of_pos hT]
    field_simp
    ring
  · have hneg : d.T<0 := lt_of_le_of_ne (le_of_not_gt hT) ht
    rw [ite_eq_right hT,ite_eq_right hT,abs_of_neg hneg]
    field_simp
    ring

theorem line_gap_pos (h : d.General) (sg : ℝ) (hsg : sg^2=1) :
    (lineA d sg)^2<(lineB d)^2+(lineC d)^2 := by
  have H := line_gap d sg hsg h.t
  have hp : 0<(d.p*d.q-2*d.T)^2/(8*|d.T|) :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h.sep)) (mul_pos (by norm_num) (abs_pos.mpr h.t))
  linarith

theorem boundary_as_chord (h : d.General) (sg : ℝ) (hsg : sg^2=1)
    (v : ℝ × ℝ) (hv : v.1^2+v.2^2=1) :
    boundaryCircleVal d sg v=0 ↔ v.2=0 ∨ lineA d sg+lineB d*v.1+lineC d*v.2=0 := by
  rw [boundary_root_split d sg hsg h.t v hv,←line_expr d sg v,sub_eq_zero]

end
end MultiplicationBudget.ARealIndex.Sphere
