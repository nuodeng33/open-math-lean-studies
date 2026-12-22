module

public import StructureCompetition.BinaryForms.HarmonicNorm

/-! First variation for any weakly inward direction, without nondegeneracy assumptions. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q : ℝ[X]} {s : ℝ}

theorem Active.square (h : Active d P s) : traceForm d P s ^ 2=1 := by
  rw [←sq_abs,show |traceForm d P s|=1 from h,one_pow]

theorem Active.ne (h : Active d P s) : traceForm d P s≠0 := by
  exact abs_ne_zero.mp ((show |traceForm d P s|=1 from h).trans_ne one_ne_zero)

theorem Active.sign (h : Active d P s) :
    traceForm d P s=1 ∨ traceForm d P s= -1 := eq_or_eq_neg_of_abs_eq h

theorem inward_feasible (hf : Feasible d P)
    (h : ∀ s∈contacts d P, traceForm d P s*traceForm d Q s<0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), spectral d (trial P Q 0 t) ≤ 1 := by
  apply compact_bound (g := fun _ => 1)
  intro s hs
  by_cases he : Active d P s
  · apply inward_at_contact hf he
    · have hh := (continuous_const (y := traceForm d P s)).mul (trace_continuous d Q)
      filter_upwards [hh.continuousAt.eventually (gt_mem_nhds (h s ⟨hs,he⟩))] with t ht
      exact le_of_lt ht
    exact Eventually.of_forall (fun t => by simp [traceForm,hom])
  exact inactive_bound hf he Q 0

theorem LocalMaximum.inward (hm : LocalMaximum d P) (hq : Form d Q)
    (h : ∀ s∈contacts d P, traceForm d P s*traceForm d Q s<0) :
    pair d P Q≤0 := by
  have hg := hm.scaled hq (show Form d 0 by simp [Form]) (r := fun _ => 1)
    (by fun_prop) rfl (inward_feasible hm.2.1 h)
  obtain ⟨t,ht,hl⟩ := (hg.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t from self_mem_nhdsWithin)).exists
  rw [show trial P Q 0 t=P+t • Q by simp [trial],energy_step,one_pow,one_mul] at ht
  apply le_of_mul_le_mul_left _ hl
  rw [mul_zero]
  linarith only [ht,mul_nonneg (sq_nonneg t) (energy_nonneg d Q)]

theorem LocalMaximum.weak (hm : LocalMaximum d P) (hq : Form d Q)
    (h : ∀ s∈contacts d P, traceForm d P s*traceForm d Q s≤0) :
    pair d P Q≤0 := by
  apply vanishing_error (b := energy d P)
  intro ε he
  have hq' := hm.inward (hq.sub (hm.1.scale ε)) (by
    intro s hs
    rw [trace_sub,trace_scale]
    linarith only [h s hs,congrArg (fun z : ℝ => ε*z) (Active.square hs.2),he])
  rw [pair_sub_right,pair_scale_right] at hq'
  exact sub_nonpos.mp hq'

end
end StructureCompetition.BinaryForms
