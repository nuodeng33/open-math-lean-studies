import FirstPoleRetained
import OrderedMassFormula

/-! Both original pencils with the exceptional packet separated out.
The two sums are over primes of different integral closures. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear MF25.BGenericSquare StagesB
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

abbrev SecondPlaces := PencilPrimes familyTwo familyTwo_special

theorem second_degree (j : Fintype SecondPlaces) :
    Module.finrank (K actualG0Family) (L 31) % 2 = I₂ j % 2 := by
  have h := physicalPoleMass_mod src₂ familyTwo familyTwo_special (family₂_sign_fixed _)
    _ _ actualSecond_original_mass j
  change Module.finrank (K actualG0Family) (L 31) % 2 =
    (Module.finrank (K MF25.BQuarterTwist.actualHFamily) (L 31) + I₂ j)%2 at h
  have he := Nat.even_iff.mp PencilTwist.d00_even
  omega

variable {Ω Γ : Type} [Field Ω] [CharZero Ω] [Algebra PencilField Ω] [IsAlgClosed Ω]
    [LinearOrderedCommGroupWithZero Γ] {ν : Valuation Ω Γ}

theorem adjusted_degree (hc : CenteredAtZero ν) (i : Fintype FirstPlaces)
    (j : Fintype SecondPlaces) :
    OrderedB.N % 2 =
      (Nat.card (NormalizedPacket ν) + firstWeight retainedAway i + I₂ j) % 2 := by
  have h := retained_parity hc i
  have hd := second_degree j
  omega

theorem degree_after_packet (hc : CenteredAtZero ν)
    (h : Nat.card (NormalizedPacket ν) = 36) (i : Fintype FirstPlaces)
    (j : Fintype SecondPlaces) :
    Nat.card (PacketSolutions ν) = 12 ∧
    OrderedB.N % 2 = (firstWeight retainedAway i + I₂ j) % 2 := by
  refine ⟨(packet_twelve_iff ν).mpr h,?_⟩
  have := adjusted_degree hc i j
  omega

theorem original_degree_criterion (hc : CenteredAtZero ν)
    (h : Nat.card (NormalizedPacket ν) = 36) (i : Fintype FirstPlaces)
    (j : Fintype SecondPlaces) :
    Even OrderedB.N ↔ firstWeight retainedAway i % 2 = I₂ j % 2 := by
  have hd := (degree_after_packet hc h i j).2
  rw [Nat.even_iff]
  omega

theorem even_real_fibres (hc : CenteredAtZero ν) (h : Nat.card (NormalizedPacket ν) = 36)
    (i : Fintype FirstPlaces) (j : Fintype SecondPlaces)
    (h₁ : Even (firstWeight retainedAway i)) (h₂ : Even (I₂ j)) :
    Even OrderedB.N ∧ ∀ y : OrderedB.Slots ℝ, ReflectionB.Ordinary y →
      Even (Nat.card (ReflectionB.Fiber y)) := by
  have hn := (original_degree_criterion hc h i j).mpr
    ((Nat.even_iff.mp h₁).trans (Nat.even_iff.mp h₂).symm)
  exact ⟨hn,fun _ hy => Nat.even_iff.mpr (hy.parity.trans (Nat.even_iff.mp hn))⟩

#print axioms second_degree
#print axioms adjusted_degree
#print axioms degree_after_packet
#print axioms original_degree_criterion
#print axioms even_real_fibres
end
end MultiplicationBudget.BReflection.GeometricMass
