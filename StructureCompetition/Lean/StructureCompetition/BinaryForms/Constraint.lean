module

public import StructureCompetition.BinaryForms.Saturation

/-! A vanishing identity from all double contacts and one additional interpolation point. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {t : ℝ}

theorem double_plus_one (hp : Form (2*d) P) (hs : ∀ s∈S, s∈period) (hc : S.card=d)
    (hd : ∀ s∈S, Vanishes (traceForm (2*d) P) s 2)
    (ht : t∈period) (hne : t∉S) (hz : traceForm (2*d) P t=0) : P=0 := by
  have hl : ∀ s∈S, s∈Ioc (-(π/2)) (-(π/2)+π) := by rwa [←period_chart]
  have h' : ∀ x∈({t} : Finset ℝ), x∈Ioc (-(π/2)) (-(π/2)+π) ∧ traceForm (2*d) P x=0 := by
    rw [←period_chart]
    simpa using And.intro ht hz
  have hm := root_union (w := fun _ => 2) hl hd h' (by simpa) le_rfl
  by_contra ne
  have h := hm.degree hp ne
  simp [hc,mul_comm] at h

def constraint (d : ℕ) (P : ℝ[X]) (c : ℝ) :=
  radial d-P^2-c • (rotor d P)^2

theorem constraint_form (hp : Form d P) (c : ℝ) :
    Form (2*d) (constraint d P c) :=
  ((radial_form d).sub (hp.pow 2)).sub ((hp.rotor.pow 2).scale _)

theorem trace_square (hp : Form d P) (x : ℝ) :
    traceForm (2*d) (P^2) x=traceForm d P x^2 := by
  rw [two_mul,sq,sq,trace_mul hp hp]

theorem constraint_value (hp : Form d P) (c t : ℝ) :
    traceForm (2*d) (constraint d P c) t =
      1-traceForm d P t^2-c*traceForm d (rotor d P) t^2 := by
  rw [constraint,trace_sub,trace_sub,trace_scale,radial_trace,trace_square hp,trace_square hp.rotor]

theorem constraint_derivative (hp : Form d P) (c t : ℝ) :
    HasDerivAt (traceForm (2*d) (constraint d P c))
      (-2*traceForm d (rotor d P) t*(traceForm d P t+c*traceForm d (rotor d (rotor d P)) t)) t := by
  have hv := (((trace_derivative hp t).pow 2).const_sub 1).sub
    (((trace_derivative hp.rotor t).pow 2).const_mul c)
  rw [show traceForm (2*d) (constraint d P c) = fun x =>
    1-traceForm d P x^2-c*traceForm d (rotor d P) x^2 from funext (constraint_value hp c)]
  convert hv using 1
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem constraint_order (hp : Form d P) (hf : Feasible d P) (ht : Active d P t) (c : ℝ) :
    Vanishes (traceForm (2*d) (constraint d P c)) t 2 := by
  have he := contact_stationary hp hf ht
  refine ⟨?_,?_,trivial⟩
  · rw [constraint_value hp,ht.square,he]
    ring
  rw [(constraint_derivative hp c t).deriv,he]
  ring

end
end StructureCompetition.BinaryForms
