module

public import StructureCompetition.BinaryForms.Coupled

/-! An independent pair of real linear forms cannot divide the angular derivative through their sum of squares. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real
variable {d : ℕ} {P D : ℝ[X]} {a b c e : ℝ}

theorem quadratic_nonzero (hi : a*e-b*c≠0) (t : ℝ) :
    traceForm 1 (lin a b) t^2+traceForm 1 (lin c e) t^2≠0 := by
  rw [traceForm,traceForm,hom_lin,hom_lin]
  intro h
  have hv := cos_sq_add_sin_sq t
  have hx : a*cos t+b*sin t=0 :=
    sq_eq_zero_iff.mp (by linarith only [h,sq_nonneg (a*cos t+b*sin t),sq_nonneg (c*cos t+e*sin t)])
  have hy : c*cos t+e*sin t=0 :=
    sq_eq_zero_iff.mp (by linarith only [h,sq_nonneg (a*cos t+b*sin t),sq_nonneg (c*cos t+e*sin t)])
  have h₁ : (a*e-b*c)*cos t=0 := by
    linarith only [congrArg (e*·) hx,congrArg (b*·) hy]
  have h₂ : (a*e-b*c)*sin t=0 := by
    linarith only [congrArg (c*·) hx,congrArg (a*·) hy]
  rw [(mul_eq_zero.mp h₁).resolve_left hi,(mul_eq_zero.mp h₂).resolve_left hi] at hv
  norm_num at hv

theorem complementary_squares {u v : ℝ} (h : u^2+v^2≠0) :
    ((u^2-v^2)/(u^2+v^2))^2 + (2*(u*v)/(u^2+v^2))^2=1 := by
  field_simp
  ring

theorem LocalMaximum.exclude_pair (hm : LocalMaximum (d+2) P) (hn : Nonconstant (d+2) P)
    (hi : a*e-b*c≠0) (hD : Form d D) :
    rotor (d+2) P ≠ (lin a b^2+lin c e^2)*D := by
  intro he
  have hd : D≠0 := by
    intro hz
    rw [hz,mul_zero] at he
    exact rotor_ne_zero hm.1 hn he
  let A := lin a b
  let B := lin c e
  let Q := (A^2-B^2)*D
  let R := (2:ℝ) • (A*B*D)
  have hA : Form 1 A := lin_form _ _
  have hB : Form 1 B := lin_form _ _
  have hq : Form (d+2) Q := by
    rw [Nat.add_comm]
    unfold Q
    rw [sq,sq]
    exact ((hA.mul hA).sub (hB.mul hB)).mul hD
  have hr : Form (d+2) R := by
    rw [Nat.add_comm]
    exact (((hA.mul hB).mul hD).scale _)
  let u := traceForm 1 A
  let v := traceForm 1 B
  let f (t : ℝ) := (u t^2-v t^2)/(u t^2+v t^2)
  let g (t : ℝ) := 2*(u t*v t)/(u t^2+v t^2)
  have hu : Continuous u := trace_continuous _ _
  have hv : Continuous v := trace_continuous _ _
  have hpos (t) : u t^2+v t^2≠0 := quadratic_nonzero hi t
  have hf : Continuous f := ((hu.pow 2).sub (hv.pow 2)).div ((hu.pow 2).add (hv.pow 2)) hpos
  have hg : Continuous g := (continuous_const.mul (hu.mul hv)).div
    ((hu.pow 2).add (hv.pow 2)) hpos
  have h₁ (t) : traceForm (d+2) Q t=f t*traceForm (d+2) (rotor (d+2) P) t := by
    obtain ⟨hs,hq',_⟩ := quadratic_pair hD A B hA hB t
    rw [show Q=(A^2-B^2)*D from rfl,hq',he,hs]
    exact (congrArg (· * traceForm d D t) (div_mul_cancel₀ _ (hpos t))).symm.trans
      (mul_assoc _ _ _)
  have h₂ (t) : traceForm (d+2) R t=g t*traceForm (d+2) (rotor (d+2) P) t := by
    obtain ⟨hs,_,hr'⟩ := quadratic_pair hD A B hA hB t
    rw [show R=(2:ℝ) • (A*B*D) from rfl,hr',he,hs]
    exact (congrArg (· * traceForm d D t) (div_mul_cancel₀ _ (hpos t))).symm.trans
      (mul_assoc _ _ _)
  have hc := hm.coupled hn hq hr f g hf hg (fun t => complementary_squares (hpos t)) h₁ h₂
  rw [he] at hc
  exact (nonreal_gap (Nat.add_le_add_right hD 2) hd hi).not_ge hc

end
end StructureCompetition.BinaryForms
