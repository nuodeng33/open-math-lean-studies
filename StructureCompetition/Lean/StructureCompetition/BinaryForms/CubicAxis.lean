module

public import StructureCompetition.BinaryForms.AxesExclude

/-! The signed cubic diagonal determines a higher norm pure power without choosing new coordinates. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {s t a b : ℝ}

def bisector (s t a b : ℝ) := atom 3 (a*cos s + b*cos t) (a*sin s + b*sin t)

def along (s t a b x : ℝ) := a*cos (x-s)+b*cos (x-t)

theorem bisector_form (s t a b : ℝ) : Form 3 (bisector s t a b) := atom_form _ _ _

theorem bisector_value (s t a b x : ℝ) :
    traceForm 3 (bisector s t a b) x=along s t a b x ^ 3 := by
  rw [traceForm,bisector,hom_atom,along,cos_sub,cos_sub]
  ring

theorem signed_square (ha : |a|=1) : a^2=1 := by rw [←sq_abs,ha,one_pow]

theorem along_square (ho : cos (s-t)=0) (ha : |a|=1) (hb : |b|=1) (x : ℝ) :
    (a*cos (x-s))^2 + (b*cos (x-t))^2=1 := by
  rw [mul_pow,mul_pow,signed_square ha,signed_square hb,one_mul,one_mul,axes_pythagoras ho]

theorem along_bound (ho : cos (s-t)=0) (ha : |a|=1) (hb : |b|=1) (x : ℝ) :
    along s t a b x^2≤2 := by
  unfold along
  linarith only [along_square ho ha hb x,sq_nonneg (a*cos (x-s)-b*cos (x-t))]

theorem bisector_energy (ho : cos (s-t)=0) (ha : |a|=1) (hb : |b|=1) :
    energy 3 (bisector s t a b)=8 := by
  have he : (a*cos s + b*cos t)^2 + (a*sin s + b*sin t)^2 = 2 := by
    rw [cos_sub] at ho
    linarith only [signed_square ha,signed_square hb,
      congrArg (fun z : ℝ => a^2*z) (cos_sq_add_sin_sq s),
      congrArg (fun z : ℝ => b^2*z) (cos_sq_add_sin_sq t),
      congrArg (fun z : ℝ => a*b*z) ho]
  rw [energy,bisector,pair_atom,hom_atom,←sq,←sq,he]
  norm_num

theorem bisector_pair (ho : cos (s-t)=0) (ha : |a|=1) (hb : |b|=1) :
    pair 3 (twoAxes 3 s t a b) (bisector s t a b)=2 := by
  have he := (cosine_rev t s).trans ho
  rw [twoAxes,pair_add,pair_scale,pair_scale,axis_pair,axis_pair,bisector_value,bisector_value]
  simp only [along,sub_self,cos_zero,ho,he,mul_one,mul_zero,add_zero,zero_add]
  rw [←pow_succ',←pow_succ',show 3+1=2*2 by decide,pow_mul,pow_mul,
    signed_square ha,signed_square hb]
  norm_num

theorem two_energy (ho : cos (s-t)=0) (ha : |a|=1) (hb : |b|=1) {d : ℕ} (hd : 0<d) :
    energy d (twoAxes d s t a b)=2 := by
  obtain ⟨h₁,h₂⟩ := axes_values hd ho a b
  rw [energy]
  conv_lhs => lhs; rw [twoAxes]
  rw [pair_add,pair_scale,pair_scale,axis_pair,axis_pair,h₁,h₂,←sq,←sq,
    signed_square ha,signed_square hb]
  norm_num

theorem cubic_axis_value (ho : cos (s-t)=0) (ha : |a|=1) (hb : |b|=1) (x : ℝ) :
    traceForm 3 (twoAxes 3 s t a b) x =
      (3*along s t a b x - along s t a b x^3)/2 := by
  have he : a^3=a := by rw [pow_succ,signed_square ha,one_mul]
  have hf : b^3=b := by rw [pow_succ,signed_square hb,one_mul]
  rw [axes_trace,along]
  have eq : (a*cos (x-s))^3+(b*cos (x-t))^3 =
      a*cos (x-s)^3+b*cos (x-t)^3 := by rw [mul_pow,mul_pow,he,hf]
  rw [←eq]
  linarith only [congrArg (fun z : ℝ => (a*cos (x-s)+b*cos (x-t))*z)
    (along_square ho ha hb x)]

end
end StructureCompetition.BinaryForms
