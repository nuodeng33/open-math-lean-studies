module

public import StructureCompetition.BinaryForms.FixedEnergy

/-! Alternating contact chains in the open half-turn preceding a marked critical line. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q : ℝ[X]} {S : Finset ℝ} {b x : ℝ}

/-- The marked direction is the right endpoint. It may be an inactive critical line. -/
structure ArcChain (d : ℕ) (P : ℝ[X]) (b : ℝ) (S : Finset ℝ) : Prop where
  form : Form d P
  feasible : Feasible d P
  critical : traceForm d (rotor d P) (b+π)=0
  location : ∀ x∈S, x∈Ioo b (b+π)
  active : ∀ x∈S, Active d P x
  alternate : ∀ u, Gap S u → traceForm d P u.1*traceForm d P u.2<0

theorem ArcChain.changes_eq (h : ArcChain d P b S) :
    changes S (traceForm d P)=gaps S := by
  ext u
  rw [change_mem,gap_mem,and_iff_left_of_imp]
  exact h.alternate u

theorem common_critical (hp : Form d P) (hq : Form d Q)
    (he : traceForm d P x=traceForm d Q x)
    (h₁ : traceForm d (rotor d P) x=0) (h₂ : traceForm d (rotor d Q) x=0) :
    Vanishes (traceForm d (P-Q)) x 2 := by
  have hh := (trace_derivative hp x).sub (trace_derivative hq x)
  rw [h₁,h₂,sub_zero] at hh
  refine ⟨by rw [trace_sub,he,sub_self],?_,trivial⟩
  rw [show traceForm d (P-Q)=traceForm d P-traceForm d Q from funext (trace_sub _ _ _),hh.deriv]

theorem common_contact (hp : Form d P) (hq : Form d Q) (hf : Feasible d P)
    (hg : Feasible d Q) (ha : Active d P x) (he : traceForm d (P-Q) x=0) :
    Vanishes (traceForm d (P-Q)) x 2 := by
  have eq := sub_eq_zero.mp ((trace_sub d P Q x).symm.trans he)
  have hb : Active d Q x := by rw [Active,←eq];exact ha
  exact common_critical hp hq eq (contact_stationary hp hf ha) (contact_stationary hq hg hb)

theorem ArcChain.expected_sign (h : ArcChain d P b S) (hq : Feasible d Q) (hx : x∈S)
    (hn : traceForm d (P-Q) x≠0) : 0<traceForm d P x*traceForm d (P-Q) x := by
  rw [trace_sub] at hn ⊢
  exact signed_margin (h.active _ hx) ((trace_le _ _ _).trans hq) hn

end
end StructureCompetition.BinaryForms
