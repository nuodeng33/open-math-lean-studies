module

public import StructureCompetition.BinaryForms.Crossing

/-! At a possibly flat contact, the two proposed corrections both point inward on a fixed neighborhood. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d : ℕ} {P Q V A B : ℝ[X]} {t : ℝ}

theorem flat_sign (hp : Form d P) (hf : Feasible d P) (ha : Active d P t)
    (hB : Form 1 B) (hA : A=rotor 1 B) (hb : traceForm 1 B t=0)
    (f : ℝ → ℝ)
    (hg : ∀ x, traceForm d (rotor d P) x = traceForm 1 B x^2*f x)
    (hq : ∀ x, traceForm d Q x = traceForm 1 A x*traceForm 1 B x*f x)
    (hv : ∀ x, traceForm d V x = traceForm 1 A x^2*f x) :
    (∀ᶠ x in 𝓝 t, traceForm d P t*traceForm d Q x≤0) ∧
      Crosses (fun x => traceForm d P t*traceForm d V x) t := by
  have he := slope_sign (trace_continuous _ _) (trace_analytic _ _ t) (trace_derivative hB)
  rw [hb] at he
  have hh : ∀ᶠ x in 𝓝 t, ∃ c : ℝ, 0<c ∧
      traceForm d (rotor d P) x=c*(x-t)*traceForm d Q x ∧
      traceForm d Q x=c*(x-t)*traceForm d V x := by
    filter_upwards [he] with x hx
    obtain ⟨c,hc,e⟩ := hx
    rw [sub_zero,←hA] at e
    refine ⟨c,hc,?_,?_⟩ <;> simp only [hg,hq,hv,e] <;> ring
  have hq' : ∀ᶠ x in 𝓝 t, traceForm d P t*traceForm d Q x≤0 := by
    filter_upwards [hh,contact_crosses hp hf ha] with x hx ht
    obtain ⟨c,hc,e,_⟩ := hx
    by_cases h : x=t
    · rw [h,hq,hb,mul_zero,zero_mul,mul_zero]
    rw [e] at ht
    apply nonpos_of_mul_nonpos_right _ (mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))
    linarith only [ht]
  refine ⟨hq',?_⟩
  filter_upwards [hh,hq'] with x hx h
  obtain ⟨c,hc,_,e⟩ := hx
  rw [e] at h
  apply nonpos_of_mul_nonpos_right _ hc
  linarith only [h]

theorem flat_inward (hp : Form d P) (hf : Feasible d P) (ha : Active d P t)
    (hB : Form 1 B) (hA : A=rotor 1 B) (hb : traceForm 1 B t=0)
    (hV : Form d V) (f : ℝ → ℝ)
    (hg : ∀ x, traceForm d (rotor d P) x = traceForm 1 B x^2*f x)
    (hq : ∀ x, traceForm d Q x = traceForm 1 A x*traceForm 1 B x*f x)
    (hv : ∀ x, traceForm d V x = traceForm 1 A x^2*f x) :
    InwardAt d P Q ((1/2:ℝ) • rotor d V) t := by
  obtain ⟨h₁,h₂⟩ := flat_sign hp hf ha hB hA hb f hg hq hv
  let g := fun x => traceForm d P t*traceForm d (rotor d V) x
  have hc : Continuous g := continuous_const.mul (trace_continuous _ _)
  have hder (x : ℝ) : HasDerivAt (fun u => traceForm d P t*traceForm d V u) (g x) x :=
    (trace_derivative hV x).const_mul _
  have han : AnalyticAt ℝ g t := analyticAt_const.mul (trace_analytic _ _ t)
  refine inward_at_contact hf ha h₁ ?_
  filter_upwards [h₂.derivative_nonpos hc han hder] with x hx
  unfold g at hx
  rw [trace_scale]
  linarith only [hx]

end
end StructureCompetition.BinaryForms
