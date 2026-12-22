module

public import StructureCompetition.BinaryForms.EqualSigns

/-! The two admissible patterns for balance and the unique admissible pattern at a nonconstant local maximum. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {S : Finset ℝ} {P : ℝ[X]} {w : ℝ → ℝ}

theorem Support.alternatives (h : Support d P S w) (hd : 3≤d) (hc : 3≤S.card)
    (hn : Nonconstant d P) :
    (Pattern d P S 1 ∧ Even d ∧ 2*S.card≤d ∧ ¬LocalMaximum d P) ∨
    (Pattern d P S (-1) ∧ Even (d-S.card) ∧ S.card≤d) := by
  obtain ⟨e,he⟩ := h.lift.pattern (by omega) hc
  rcases eq_or_eq_neg_of_abs_eq he.unit with rfl|rfl
  · left
    have hh := he.even h
    refine ⟨he,hh,?_⟩
    obtain ⟨n,hk⟩ := hh
    rw [←two_mul] at hk
    subst d
    obtain ⟨s,hs⟩ := h.nonempty
    exact h.equal_signs hn (h.sign s hs) (fun x hx => he.same x hx s hs)
  exact .inr ⟨he,he.parity h hn,h.size hn⟩

theorem Support.alternating (h : Support d P S w) (hd : 3≤d)
    (hm : LocalMaximum d P) (hn : Nonconstant d P) :
    3≤S.card ∧ Pattern d P S (-1) ∧ Even (d-S.card) ∧ S.card≤d := by
  have hc := h.large hm hd
  exact ⟨hc,(h.alternatives hd hc hn).resolve_left (fun h₁ => h₁.2.2.2 hm)⟩

end
end StructureCompetition.BinaryForms
