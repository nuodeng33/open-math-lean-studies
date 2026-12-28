module

public import AEndWinding.FourCrossings
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section
namespace MultiplicationBudget.AEndWinding
open Set Filter Topology unitInterval
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

theorem unitDirection_exp_pi_div_two_iff (A B : ℝ → ℝ)
    (hne : ∀ r,(A r,B r)≠(0,0)) (t : ℝ) :
    unitDirection A B hne t=Circle.exp (Real.pi/2) ↔ A t=0 ∧ 0<B t := by
  have hn : 0<‖pairComplex A B t‖ := norm_pos_iff.mpr (pairComplex_ne A B hne t)
  constructor
  · intro he
    have hr := congrArg (fun c : Circle => (c:ℂ).re) he
    have hi := congrArg (fun c : Circle => (c:ℂ).im) he
    rw [unitDirection_re] at hr
    rw [unitDirection_im] at hi
    simp only [Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Real.cos_pi_div_two] at hr
    simp only [Circle.coe_exp,Complex.exp_ofReal_mul_I_im,Real.sin_pi_div_two] at hi
    exact ⟨(div_eq_zero_iff.mp hr).resolve_right hn.ne',by linarith [(div_eq_iff hn.ne').mp hi]⟩
  · rintro ⟨ha,hb⟩
    have hnB : ‖pairComplex A B t‖=B t := by
      rw [Complex.norm_def]
      change Real.sqrt (A t*A t+B t*B t)=B t
      rw [ha,zero_mul,zero_add,←pow_two,Real.sqrt_sq hb.le]
    apply Circle.ext
    apply Complex.ext
    · rw [unitDirection_re,ha,zero_div,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Real.cos_pi_div_two]
    · rw [unitDirection_im,hnB,div_self hb.ne',Circle.coe_exp,Complex.exp_ofReal_mul_I_im,Real.sin_pi_div_two]

def extendedAngle (α : C(I,ℝ)) (r : ℝ) := α (projIcc 0 1 (by norm_num) r)
def seamHeight (α : C(I,ℝ)) (r : ℝ) := (extendedAngle α r-Real.pi/2)/(2*Real.pi)

theorem extendedAngle_eq (α : C(I,ℝ)) (r : I) : extendedAngle α r=α r := by
  unfold extendedAngle
  rw [projIcc_of_mem _ r.property]

theorem seamHeight_cont (α : C(I,ℝ)) : Continuous (seamHeight α) := by
  have h : Continuous (extendedAngle α) := α.continuous.comp continuous_projIcc
  unfold seamHeight
  fun_prop

theorem lift_exp (A B : ℝ → ℝ) (hne : ∀ r,(A r,B r)≠(0,0))
    (hA : Continuous A) (hB : Continuous B) (heA : A 1=A 0) (heB : B 1=B 0)
    (α : C(I,ℝ)) (hα : ((↑) : ℝ → AddCircle (2*Real.pi)) ∘ α=directionLoop A B hne hA hB heA heB)
    (r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
    Circle.exp (extendedAngle α r)=unitDirection A B hne r := by
  let t : I := ⟨r,hr⟩
  have he : (α t : AddCircle (2*Real.pi))=AddCircle.homeomorphCircle'.symm (unitDirection A B hne r) :=
    congrFun hα t
  have hh := congrArg AddCircle.homeomorphCircle' he
  rw [AddCircle.homeomorphCircle'_apply_mk,AddCircle.homeomorphCircle'.apply_symm_apply] at hh
  change Circle.exp (extendedAngle α t)=_
  rwa [extendedAngle_eq]

theorem height_integer_iff (A B : ℝ → ℝ) (hne : ∀ r,(A r,B r)≠(0,0))
    (hA : Continuous A) (hB : Continuous B) (heA : A 1=A 0) (heB : B 1=B 0)
    (α : C(I,ℝ)) (hα : ((↑) : ℝ → AddCircle (2*Real.pi)) ∘ α=directionLoop A B hne hA hB heA heB)
    (r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
    (∃ k : ℤ, seamHeight α r=k) ↔ A r=0 ∧ 0<B r := by
  have he := lift_exp A B hne hA hB heA heB α hα r hr
  rw [←unitDirection_exp_pi_div_two_iff A B hne r,←he,Circle.exp_eq_exp]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    have hh := (div_eq_iff (by positivity : (2*Real.pi:ℝ)≠0)).mp hk
    linarith
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    apply (div_eq_iff (by positivity : (2*Real.pi:ℝ)≠0)).mpr
    change extendedAngle α r-Real.pi/2=(k:ℝ)*(2*Real.pi)
    linarith

theorem lift_cos_eq (A B : ℝ → ℝ) (hne : ∀ r,(A r,B r)≠(0,0))
    (hA : Continuous A) (hB : Continuous B) (heA : A 1=A 0) (heB : B 1=B 0)
    (α : C(I,ℝ)) (hα : ((↑) : ℝ → AddCircle (2*Real.pi)) ∘ α=directionLoop A B hne hA hB heA heB)
    (r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
    Real.cos (extendedAngle α r)=A r/‖pairComplex A B r‖ := by
  have H := congrArg (fun c : Circle => (c:ℂ).re) (lift_exp A B hne hA hB heA heB α hα r hr)
  simpa only [Circle.coe_exp,Complex.exp_ofReal_mul_I_re,unitDirection_re] using H

theorem height_cos_shift (α : C(I,ℝ)) (r : ℝ) (k : ℤ) :
    Real.cos (extendedAngle α r)=-Real.sin ((seamHeight α r-(k:ℝ))*(2*Real.pi)) := by
  have he : extendedAngle α r=(Real.pi/2+(seamHeight α r-(k:ℝ))*(2*Real.pi))+(k:ℝ)*(2*Real.pi) := by
    unfold seamHeight
    field_simp
    ring
  rw [he,Real.cos_periodic.int_mul k,Real.cos_add,Real.cos_pi_div_two,Real.sin_pi_div_two,zero_mul,one_mul,zero_sub]

theorem height_above_of_neg (α : C(I,ℝ)) (r : ℝ) (k : ℤ)
    (hclose : |seamHeight α r-(k:ℝ)|<1/4)
    (hcos : Real.cos (extendedAngle α r)<0) :
    (k:ℝ)<seamHeight α r := by
  by_contra hh
  have hle : seamHeight α r-(k:ℝ)≤0 := sub_nonpos.mpr (le_of_not_gt hh)
  have hπ : 0<2*Real.pi := by positivity
  have hlow : -Real.pi≤(seamHeight α r-(k:ℝ))*(2*Real.pi) := by
    nlinarith [mul_lt_mul_of_pos_right (abs_lt.mp hclose).1 hπ,Real.pi_pos]
  have hsin := Real.sin_nonpos_of_nonpos_of_neg_pi_le (mul_nonpos_of_nonpos_of_nonneg hle hπ.le) hlow
  rw [height_cos_shift α r k] at hcos
  linarith

theorem height_below_of_pos (α : C(I,ℝ)) (r : ℝ) (k : ℤ)
    (hclose : |seamHeight α r-(k:ℝ)|<1/4)
    (hcos : 0<Real.cos (extendedAngle α r)) :
    seamHeight α r<(k:ℝ) := by
  by_contra hh
  have hle : 0≤seamHeight α r-(k:ℝ) := sub_nonneg.mpr (le_of_not_gt hh)
  have hπ : 0<2*Real.pi := by positivity
  have hhigh : (seamHeight α r-(k:ℝ))*(2*Real.pi)≤Real.pi := by
    nlinarith [mul_lt_mul_of_pos_right (abs_lt.mp hclose).2 hπ,Real.pi_pos]
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hle hπ.le) hhigh
  rw [height_cos_shift α r k] at hcos
  linarith

end
end MultiplicationBudget.AEndWinding
