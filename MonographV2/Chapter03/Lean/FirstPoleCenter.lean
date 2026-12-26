import FirstPoleRational
import FirstPoleFiber
import SixthPacketCenter
import BRowNaturalFiber

/-! The sixth packet is a subset of the original escaping set. No
integrality of the auxiliary displacement u is assumed. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear Polynomial MF25.BGenericSquare BRowBridge MultiplicationBudget.StagesB
open MF25.ReflectionSixthPacket.Chart
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000

variable {Ω Γ : Type} [Field Ω] [CharZero Ω] [Algebra PencilField Ω]
    [LinearOrderedCommGroupWithZero Γ] (ν : Valuation Ω Γ)

/-- Count all unbounded physical coordinates on the centered ordered chart. -/
def escapes (x : AffineB.Fiber (target Ω dst₁)) := ¬∀ j, ν (x.val j) ≤ 1

def packet (x : AffineB.Fiber (target Ω dst₁)) :=
  Original (center ν) (target Ω dst₁ 29)
    (attach (NormalB.target (target Ω dst₁)) ((solutionEquiv _ ) x).val)

variable {ν} (hc : CenteredAtZero ν)
include hc in
theorem extracted_f_bound (x : AffineB.Fiber (target Ω dst₁))
    (hx : ∀ j, ν (x.val j) ≤ 1) :
    ν ((solutionEquiv (target Ω dst₁) x).val.f) ≤ 1 := by
  let u := (baseMap Ω).comp (C.comp (algebraMap ℚ (L 31)))
  have hu (r : ℚ) : u r ∈ ν.integer := hc.bound _
  let := (u.codRestrict ν.integer hu).toAlgebra
  let v : ν.integer →ₐ[ℚ] Ω := rat ν.integer.subtype
  let z : AffineB.Labels ν.integer := fun j => ⟨x.val j,hx j⟩
  have hz : v ∘ z = x.val := rfl
  have eq := extract_map_on_fiber v (AffineB.F_top z) z rfl
  rw [AffineB.map_F] at eq
  change mapInput v (extract (AffineB.F z) z) = extract (AffineB.F (v ∘ z)) (v ∘ z) at eq
  rw [hz,x.property] at eq
  change ν (extract (NormalB.target (target Ω dst₁)) x.val).f ≤ 1
  rw [←eq]
  exact (extract (AffineB.F z) z).f.property

include hc in
theorem packet_escapes (x : AffineB.Fiber (target Ω dst₁))
    (hx : packet ν x) : escapes ν x := by
  intro h
  have hf := extracted_f_bound hc x h
  obtain ⟨_,_,_,Z,hZ,hcenter⟩ := hx
  change Z ^ 3 * ((solutionEquiv (target Ω dst₁) x).val.f) = 1 at hZ
  have small : ν Z ^ 3 < 1 := pow_lt_one₀ zero_le hcenter.1 (by decide)
  have ht := lt_of_le_of_lt (mul_le_of_le_one_right (show 0 ≤ ν Z ^ 3 from zero_le) hf) small
  rw [←map_pow,←map_mul,hZ,map_one] at ht
  exact (lt_irrefl _) ht

variable [IsAlgClosed Ω]

theorem escape_equiv :
    Nonempty ({σ : FirstEmb Ω // ¬∀ j, ν (σ (physical src₁ j)) ≤ 1} ≃
      {x : AffineB.Fiber (target Ω dst₁) // escapes ν x}) :=
  ⟨Equiv.subtypeEquiv (originalEquiv Ω) fun σ => by
    unfold escapes
    simp only [original_coordinates]⟩

#print axioms extracted_f_bound
#print axioms packet_escapes
#print axioms escape_equiv
end
end MultiplicationBudget.BReflection.GeometricMass
