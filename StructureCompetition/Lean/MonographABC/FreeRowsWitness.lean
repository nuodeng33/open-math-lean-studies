module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Direct six-gate witness against the old two-column restriction

Sources at ebd7f53001554bc0566b20fc881f3adabeaf2797 under
MultiplicationBudget/degree32/synthesis:
* reflection-free-rows.md, lines 7–26 and 34–48 (parameter values and rows);
* inputs/five-d/verify.py, lines 92–108 (ordered gates, direct output and
  last factor including the constant readout).

This proof checks the specific polynomial over ℚ by monic division.
It does not use the Jacobian computation or claim generic finiteness.
-/

open Polynomial
noncomputable section
namespace MonographABC.FreeRowsWitness

def octic : ℚ[X] := (X^4 + 3*X^2 - X) * (X^4 + 2*X^2 - 2*X)
def twelfth : ℚ[X] := (octic - 2*X + X^2) * (X^4 + X^2)
def twentieth : ℚ[X] := (twelfth - 2*X) * (octic - X + 2*X^2 - 2*X^4)
def finalFactor : ℚ[X] := twelfth - 2*X - 2*X^2 - X^4 - octic
def lastGate : ℚ[X] := (twentieth - X - X^4 - octic + twelfth) * finalFactor
def output : ℚ[X] :=
  -2 + X + 2*X^2 + 2*X^4 + 2*octic + 2*twelfth - 2*twentieth + lastGate

def D : ℚ[X] := finalFactor - 2
def V : ℚ[X] := X^8 + 5*X^6 - 3*X^5 + 5*X^4 - 8*X^3 + 8*X^2 - 4*X + 3
def W : ℚ[X] := X^4 + X^2
def L : ℚ[X] := -(9*X^6) + 5*X^5 - 15*X^4 + 10*X^3 - 7*X^2 - 2*X - 2
def P : ℚ[X] :=
  -(5*X^11) + 7*X^10 - 27*X^9 + 53*X^8 - 61*X^7 + 112*X^6 -
    97*X^5 + 76*X^4 - 36*X^3 + 20*X^2 - 3*X + 10
def R : ℚ[X] := 4*X^8 + 20*X^6 - 12*X^5 + 28*X^4 - 32*X^3 + 18*X^2 + 7*X + 6

theorem expanded :
    D = X^12 + 6*X^10 - 3*X^9 + 10*X^8 - 11*X^7 + 4*X^6 - 7*X^5 -
        4*X^4 + 6*X^3 - 4*X^2 - 2*X - 2 := by
  unfold D finalFactor twelfth octic
  ring

set_option maxHeartbeats 1000000 in
theorem division :
    output /ₘ D /ₘ D = V ∧ (output /ₘ D) %ₘ D = P ∧
    output %ₘ D = R ∧ D /ₘ V = W ∧ D %ₘ V = L := by
  have md : D.Monic := by rw [expanded]; monicity!
  have mv : V.Monic := by unfold V; monicity!
  have dd : D.degree = 12 := by rw [expanded]; compute_degree!
  have dv : V.degree = 8 := by unfold V; compute_degree!
  have h₁ := div_modByMonic_unique (P + D*V) R md (f := output)
    ⟨by unfold output lastGate D finalFactor twentieth twelfth octic P V R; ring,
     by rw [dd]; unfold R; compute_degree!⟩
  have h₂ := div_modByMonic_unique V P md (f := P + D*V)
    ⟨rfl, by rw [dd]; unfold P; compute_degree!⟩
  have h₃ := div_modByMonic_unique W L mv (f := D)
    ⟨by rw [expanded]; unfold L V W; ring, by rw [dv]; unfold L; compute_degree!⟩
  rw [h₁.1]
  exact ⟨h₂.1, h₂.2, h₁.2, h₃⟩

/-- Read all coefficients from the raw output and recovered factor. The two
discrepancies are nonzero even though both original divisions are monic. -/
theorem discrepancies :
    let v := output /ₘ D /ₘ D
    let p := (output /ₘ D) %ₘ D
    let w := D /ₘ v
    let l := D %ₘ v
    let A := v.coeff 6
    let h := v.coeff 3 - A * w.coeff 1 - v.coeff 5 * w.coeff 2 + 2*w.coeff 2*w.coeff 1
    let α := p.coeff 11 / h
    h = -5 ∧ α = 1 ∧ p.coeff 10 + α*l.coeff 6 = -2 ∧
      p.coeff 9 - α*(A*h - l.coeff 5) = 3 := by
  obtain ⟨hv, hp, _, hw, hl⟩ := division
  simp only [hv, hp, hw, hl]
  norm_num [V, P, L, W, coeff_X_pow, coeff_X]

#print axioms octic
#print axioms twelfth
#print axioms twentieth
#print axioms finalFactor
#print axioms lastGate
#print axioms output
#print axioms D
#print axioms V
#print axioms W
#print axioms L
#print axioms P
#print axioms R
#print axioms expanded
#print axioms division
#print axioms discrepancies

end MonographABC.FreeRowsWitness
