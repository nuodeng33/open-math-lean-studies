import FirstPoleSelect
import FirstPoleWindow

/-! The order of charts at an actual point of the ordered affine fiber.
The labels have not been specialized to numerical values. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear Polynomial MF25.BGenericSquare StagesB BRowBridge
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

variable {Ω Γ : Type} [Field Ω] [CharZero Ω] [Algebra PencilField Ω]
    [LinearOrderedCommGroupWithZero Γ] {ν : Valuation Ω Γ}

omit [CharZero Ω] in
theorem CenteredAtZero.integer_unit (hc : CenteredAtZero ν) (n : ℕ) (hn : n ≠ 0) :
    ν (n:Ω)=1 := by
  have h := hc.unit (n : L 31) (Nat.cast_ne_zero.mpr hn)
  rwa [map_natCast,map_natCast] at h

omit [CharZero Ω] in
theorem high_target (hc : CenteredAtZero ν) (x : AffineB.Fiber (target Ω dst₁)) :
    Six.bounded ν (Six.top (AffineB.F x.val) 32) := by
  have h := (AffineB.output_iff x.val _).mp x.property
  have bound (i : Fin 31) : ν ((AffineB.F x.val).coeff i.val) ≤ 1 := by
    change ν (OrderedB.values (AffineB.F x.val) i) ≤ 1
    rw [h,target_eq]
    exact hc.bound _
  exact ⟨bound 30,bound 29,bound 28,bound 27,bound 26,bound 25⟩

def highCoeffs (x : AffineB.Labels Ω) := Six.top (AffineB.twelfth x) 12

def Alternatives (v : Valuation Ω Γ) (x : AffineB.Labels Ω) : Prop :=
  Six.bounded v (highCoeffs x) ∨
  ∃ r : Ω, r≠0 ∧ v r<1 ∧ Six.bounded v ((highCoeffs x).atScale r) ∧
    Six.Leading v ((highCoeffs x).atScale r) (r^6*(originalRows x).F) (r^7*(originalRows x).G)

variable [IsAlgClosed Ω]
theorem physical_alternatives (hc : CenteredAtZero ν) (x : AffineB.Fiber (target Ω dst₁)) :
    Alternatives ν x.val := by
  have h₂ : ν 2 = 1 := by simpa using hc.integer_unit 2 (by decide)
  have h₃ : ν 3 = 1 := by simpa using hc.integer_unit 3 (by decide)
  exact Six.weighted_alternatives ν h₂.le h₃ (Six.physical x.val) (high_target hc x)

theorem first_prime_chart (hc : CenteredAtZero ν) (i : Fintype FirstPlaces)
    (q : FirstPlaces) (hq : retainedAway q) (hw : weightOf q ≠ 0) :
    ∃ σ : FirstEmb Ω, supports ν q σ ∧ escapes ν (original Ω σ) ∧
      ¬packet ν (original Ω σ) ∧ Alternatives ν (original Ω σ).val := by
  let := pencilAlgebra familyOne familyOne_injective
  let := pencilBaseAlgebra familyOne familyOne_injective
  obtain ⟨σ,hs⟩ := sheet_at hc i q hw
  refine ⟨σ,hs,?_,?_,physical_alternatives hc _⟩
  · intro fin
    exact hq.2.1 (fun j => (hs _).mp (fin j))
  · intro packetσ
    rw [packet_readout] at packetσ
    have sm : (fun x => ν (σ x)<1) =
        inMaximal PencilSource (zeroPrime (L 31)) q := by
      funext x
      exact propext ((hs.small x).trans (original_small q x))
    rw [sm] at packetσ
    exact hq.2.2 packetσ

#print axioms CenteredAtZero.integer_unit
#print axioms high_target
#print axioms physical_alternatives
#print axioms first_prime_chart
end
end MultiplicationBudget.BReflection.GeometricMass
