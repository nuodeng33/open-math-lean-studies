module

public import StructureCompetition.BinaryForms.ChebDefect

/-! The polynomial identity behind the one-inactive-direction normal form and its sharp differential inequality. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {a b : ℝ}

theorem cheb_identity (hd : 0<d) (ha : |a|=1) (hp : 0<b) (hb : b<1) (s : ℝ) :
    radial d-(a • cheb d b s)^2=(chebQuotient d a b s)^2 * chebQuadratic d b s := by
  have hq : Form (d-1) (chebQuotient d a b s) := (chebU_form _ _ _).scale _
  have hz := cheb_quadratic_form d b s
  have ht := (hq.pow 2).mul hz
  have he : 2*(d-1)+2=2*d := by omega
  rw [he] at ht
  refine trace_ext ((radial_form d).sub (((cheb_form d b s).scale a).pow 2)) ht
    (fun t _ => ?_)
  have hv := trace_mul (hq.pow 2) hz t
  rw [he,trace_square hq] at hv
  rw [trace_sub,radial_trace,trace_square ((cheb_form _ _ _).scale _),hv,cheb_defect hd ha hp hb]

theorem cheb_bernstein (hd : 0<d) (ha : |a|=1) (hp : 0<b) (hb : b<1) (s t : ℝ) :
    let P := a • cheb d b s
    traceForm d P t^2+(traceForm d (rotor d P) t/d)^2≤1 := by
  have hv : |b|<1 := (abs_of_pos hp).trans_lt hb
  have hh := cheb_defect hd ha hp hb s t
  rw [cheb_quadratic_value] at hh
  dsimp only
  rw [cheb_derivative hd hv,div_pow,mul_pow,mul_comm (sin (t-s)^2),mul_div_assoc]
  linarith only [hh,mul_nonneg (sq_nonneg (traceForm (d-1) (chebQuotient d a b s) t))
    (extra_positive hd hp hb).le]

theorem inactive_identity (hd : 3≤d) (hp : Form d P) (hf : Feasible d P)
    (hn : Nonconstant d P) (hg : (critical d P).ncard=d) (hc : (contacts d P).ncard+1=d) :
    ∃ s∈critical d P, ∃ (Q : ℝ[X]) (c : ℝ), Form (d-1) Q ∧ 0<c ∧ rotor d P=Q*transverse s ∧
      radial d-P^2=Q^2 * (((d:ℝ)^2)⁻¹ • (transverse s)^2+c • radial 1) := by
  obtain ⟨s,hs,_,a,b,ha,hb,hu,rfl⟩ := one_inactive_normal hd hp hf hn hg hc
  have hp' := (cos_step_pos hd).trans hb
  have hd' : 0<d := by omega
  exact ⟨s,hs,_,_,(chebU_form _ _ _).scale _,extra_positive hd' hp' hu,
    cheb_factor hd' ((abs_of_pos hp').trans_lt hu) a s,cheb_identity hd' ha hp' hu s⟩

end
end StructureCompetition.BinaryForms
