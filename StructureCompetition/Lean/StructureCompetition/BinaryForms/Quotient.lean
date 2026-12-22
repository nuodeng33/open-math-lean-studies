module

public import StructureCompetition.BinaryForms.Flat

/-! Away from the selected line a quotient of linear forms determines the angular displacement. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d : ℕ} {P Q V A B : ℝ[X]} {t : ℝ}

theorem rotation_quotient (hp : Form d P) (hf : Feasible d P) (ha : Active d P t)
    (hA : Form 1 A) (hB : Form 1 B) (hb : traceForm 1 B t≠0)
    (hV : Form d V) (f : ℝ → ℝ)
    (hg : ∀ x, traceForm d (rotor d P) x = traceForm 1 B x^2*f x)
    (hq : ∀ x, traceForm d Q x = traceForm 1 A x*traceForm 1 B x*f x)
    (hv : ∀ x, traceForm d V x = traceForm 1 A x^2*f x) :
    RotationAt d P Q ((1/2:ℝ) • rotor d V) t := by
  let a (x : ℝ) := traceForm 1 A x / traceForm 1 B x
  have hd : DifferentiableAt ℝ a t :=
    (trace_derivative hA t).differentiableAt.div (trace_derivative hB t).differentiableAt hb
  have hn := (trace_continuous _ B).continuousAt.eventually_ne hb
  refine ⟨a,hd.continuousAt,?_,?_⟩
  · filter_upwards [hn] with x hx
    rw [hq,hg]
    unfold a
    field_simp
  have hy : traceForm d V =ᶠ[𝓝 t] (fun x => a x^2*traceForm d (rotor d P) x) := by
    filter_upwards [hn] with x hx
    rw [hv,hg]
    unfold a
    field_simp
  have h₁ := (hd.pow 2).hasDerivAt.mul (trace_derivative hp.rotor t)
  have e := (trace_derivative hV t).unique (h₁.congr_of_eventuallyEq hy)
  rw [contact_stationary hp hf ha,mul_zero,zero_add,Pi.pow_apply] at e
  rw [trace_scale,e]
  ring

theorem LocalMaximum.double_variation (hm : LocalMaximum d P)
    (hB : Form 1 B) (hA : A=rotor 1 B) (hQ : Form d Q) (hV : Form d V) (f : ℝ → ℝ)
    (hg : ∀ x, traceForm d (rotor d P) x = traceForm 1 B x^2*f x)
    (hq : ∀ x, traceForm d Q x = traceForm 1 A x*traceForm 1 B x*f x)
    (hv : ∀ x, traceForm d V x = traceForm 1 A x^2*f x) :
    energy d Q ≤ pair d (rotor d P) V := by
  have hc : Compares d P Q ((1/2:ℝ) • rotor d V) := by
    intro t ht
    by_cases hb : traceForm 1 B t=0
    · exact .inr (flat_inward hm.1 hm.2.1 ht.2 hB hA hb hV f hg hq hv)
    exact .inl (rotation_quotient hm.1 hm.2.1 ht.2 (hA.symm ▸ hB.rotor) hB hb hV f hg hq hv)
  have h₁ := hm.first hQ (by
    intro t ht
    have e := contact_stationary hm.1 hm.2.1 ht.2
    rw [hg] at e
    rw [hq]
    rcases mul_eq_zero.mp e with hz|hz
    · rw [sq_eq_zero_iff.mp hz,mul_zero,zero_mul]
    · rw [hz,mul_zero])
  have h₂ := hm.second hQ (hV.rotor.scale (1/2:ℝ)) hc h₁
  rw [pair_scale_right] at h₂
  linarith only [h₂,skew_identity hm.1 hV]

end
end StructureCompetition.BinaryForms
