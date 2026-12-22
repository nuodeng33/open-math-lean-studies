module

public import StructureCompetition.BinaryForms.TopAmplitude

/-! Choose a signed harmonic agreeing in value and first derivative with a hypothetical violation of the refined Bernstein bound. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {x y : ℝ} {P : ℝ[X]}

theorem large_phase (hx : |x|≤1) (hv : 1<x^2+y^2) :
    ∃ a u : ℝ, 1 < |a| ∧ u∈Ioo 0 π ∧ a*cos u=x ∧ -(a*sin u)=y := by
  let A := Real.sqrt (x^2+y^2)
  have hA : A^2=x^2+y^2 := Real.sq_sqrt (by positivity)
  have hp : 1<A := by
    apply (sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp
    rw [hA,one_pow]
    exact hv
  let a := if y≤0 then A else -A
  have ha : |a|=A := by
    unfold a
    split <;> simp [abs_of_pos (zero_lt_one.trans hp)]
  have hu : |x/a|<1 := by rw [abs_div,ha];exact (div_lt_one (zero_lt_one.trans hp)).mpr (hx.trans_lt hp)
  let u := arccos (x/a)
  have hn : a≠0 := abs_pos.mp ((zero_lt_one.trans hp).trans_eq ha.symm)
  have h₁ : u∈Ioo 0 π := ⟨arccos_pos.mpr (abs_lt.mp hu).2,arccos_lt_pi.mpr (abs_lt.mp hu).1⟩
  have h₂ : a*cos u=x := by
    unfold u
    rw [cos_arccos (abs_lt.mp hu).1.le (abs_lt.mp hu).2.le,mul_div_cancel₀ _ hn]
  refine ⟨a,u,hp.trans_eq ha.symm,h₁,h₂,?_⟩
  have he : (-(a*sin u))^2=y^2 := by
    have h : a^2=x^2+y^2 := by rw [←sq_abs,ha,hA]
    rw [neg_sq,mul_pow,sin_sq,mul_sub,←mul_pow,h₂,h,mul_one]
    ring
  have hs := sin_pos_of_pos_of_lt_pi h₁.1 h₁.2
  by_cases hy : y≤0
  · have h : 0≤a*sin u := mul_nonneg (by unfold a;rw [ite_eq_left hy];linarith) hs.le
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with ht|ht
    · exact ht
    linarith only [h,hy,ht]
  have h : a*sin u≤0 := mul_nonpos_of_nonpos_of_nonneg
    (by unfold a;rw [ite_eq_right hy];linarith) hs.le
  exact (sq_eq_sq₀ (neg_nonneg.mpr h) (not_le.mp hy).le).mp he

theorem wave_derivative (d : ℕ) (a t : ℝ) :
    traceForm d (rotor d (wave d a)) t= -sin (a+d*t)*d := by
  have hh := trace_derivative (wave_form d a) t
  rw [show traceForm d (wave d a)=fun u => cos (a+d*u) by funext u;rw [wave_trace]] at hh
  apply hh.unique
  simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (d:ℝ)).const_add a).cos

theorem scaled_derivative (hp : Form d P) (a t : ℝ) :
    traceForm d (rotor d (a • P)) t=a*traceForm d (rotor d P) t := by
  have hh := trace_derivative (hp.scale a) t
  rw [show traceForm d (a • P)=fun u => a*traceForm d P u from funext (trace_scale _ _ _)] at hh
  exact hh.unique ((trace_derivative hp t).const_mul a)

end
end StructureCompetition.BinaryForms
