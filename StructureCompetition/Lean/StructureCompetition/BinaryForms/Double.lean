module

public import StructureCompetition.BinaryForms.Critical

/-! A direction vanishing twice at every active line is impossible at a nonconstant local maximum. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d e : ℕ} {P Q : ℝ[X]}

open Real

theorem double_zero_rotation {t : ℝ} (hp : Form d P) (hq : Form d Q)
    (hc : traceForm d (rotor d P) t=0) (hs : traceForm d (rotor d (rotor d P)) t≠0)
    (h₁ : traceForm d Q t=0) (h₂ : deriv (traceForm d Q) t=0) :
    RotationAt d P Q 0 t := by
  let g := dslope (traceForm d (rotor d P)) t
  let f := dslope (traceForm d Q) t
  have hg : ContinuousAt g t := continuousAt_dslope_same.mpr
    (trace_derivative hp.rotor t).differentiableAt
  have hf : ContinuousAt f t := continuousAt_dslope_same.mpr
    (trace_derivative hq t).differentiableAt
  have hz : g t≠0 := by unfold g;rw [dslope_same,(trace_derivative hp.rotor _).deriv];exact hs
  refine ⟨fun x => f x/g x,hf.div hg hz,?_,?_⟩
  · filter_upwards [hg.eventually_ne hz] with x hx
    have hv : (x-t)*g x=traceForm d (rotor d P) x := by
      simpa only [hc,sub_zero,smul_eq_mul] using sub_smul_dslope (traceForm d (rotor d P)) t x
    have hw : (x-t)*f x=traceForm d Q x := by
      simpa only [h₁,sub_zero,smul_eq_mul] using sub_smul_dslope (traceForm d Q) t x
    rw [←hv,←hw,mul_comm (x-t) (g x),←mul_assoc,div_mul_cancel₀ _ hx,mul_comm]
  have he : f t=0 := by unfold f;rw [dslope_same,h₂]
  dsimp only
  rw [he]
  simp [traceForm,hom]

theorem LocalMaximum.no_double_zero (hm : LocalMaximum d P) (hn : Nonconstant d P) (hd : 2≤d)
    (hq : Form d Q) (hne : Q≠0)
    (h : ∀ t∈contacts d P, traceForm d Q t=0 ∧ deriv (traceForm d Q) t=0) : False := by
  have e := hm.rotating hq (show Form d 0 by simp [Form]) (by
    intro t ht
    have hc := contacts_critical hm.1 hm.2.1 ht
    exact double_zero_rotation hm.1 hq hc.2 (hm.critical_simple hn hd hc) (h t ht).1 (h t ht).2)
  have h₀ : pair d P 0=0 := by simp [pair]
  rw [h₀,mul_zero,add_zero] at e
  exact (energy_pos hq hne).not_ge e

theorem padded_square (h : Form e Q) (hd : e+e≤d) {t : ℝ} (hz : traceForm e Q t=0) :
    traceForm d (Q^2) t=0 ∧ deriv (traceForm d (Q^2)) t=0 := by
  let k := d-(e+e)
  have he : e+e+k=d := Nat.add_sub_of_le hd
  have h₁ : Form k 1 := by simp [Form]
  have eq : traceForm d (Q^2) = (traceForm e Q*traceForm e Q)*traceForm k 1 := by
    funext x
    conv_lhs => rw [←he,sq,←mul_one (Q*Q),trace_mul (h.mul h) h₁,trace_mul h h]
    rfl
  rw [eq]
  have hh := trace_derivative h t
  have ha := (hh.mul hh).mul (trace_derivative h₁ t)
  rw [ha.deriv]
  simp [hz]

end
end StructureCompetition.BinaryForms
