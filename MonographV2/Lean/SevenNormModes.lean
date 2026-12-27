import SevenPhysicalScale
open Polynomial MultiplicationBudget Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

/-- The actual first-cone convention of updated ADJOINT-CONE-44:
a=1, x5=ξ and T=ξ/Ω may have either sign. This is the original residual
chart, not an independent alternative positive-scale program. -/
theorem sevenFirstConePhysical (c γ Ω ξ : ℝ) (x : Fin 37 → ℝ)
    (b : Fin 45 → ℝ) (hΩ : Ω ≠ 0) (hξ : ξ ≠ 0)
    (hx : x 5=ξ)
    (htop : b 44=1 ∧ b 43=0 ∧ b 42=0 ∧ b 41=1 ∧ b 39=Ω)
    (hg : g7 (x 0) (x 4) (sevenW x 1 (x 5)) (sevenD x) (sevenE x 1) ≠ 0)
    (hk : 0 < x 21)
    (heq : ∀ i : Fin 45, sevenActive i.val →
      sevenY x 1 (x 5) (sevenNormTau γ (ξ/Ω) 1) (sevenNormRho c γ (ξ/Ω) 1)
        ⟨i.val,by omega⟩ = sevenNormSlots (ξ/Ω) 1 b i) :
    Computes (inputs ℝ) 7 (decodeSlots ((X:P)^2+C c) (C γ*X) b) := by
  have hT : ξ/Ω ≠ 0 := div_ne_zero hξ hΩ
  have hrel : 1*Ω*(ξ/Ω)=ξ := by
    rw [one_mul, ←mul_div_assoc, mul_comm Ω ξ, mul_div_cancel_right₀ _ hΩ]
  apply sevenNormPhysical (ξ/Ω) c γ 1 Ω x b hT one_ne_zero htop
  · simpa only [hx,hrel] using hg
  · exact hk
  · intro i hi
    simpa only [hx,hrel] using heq i hi

/-- The exact positive central-rectangle specialization:
T=s², a=s³, τ=1 and ρ=−c s² for normalized |γ|=1. -/
theorem sevenCentralScale (c γ Ω s : ℝ) (hs : 0<s) (hγ : γ^2=1) :
    sevenNormTau γ (s^2) (s^3)=1 ∧
    sevenNormRho c γ (s^2) (s^3) = -c*s^2 ∧
    s^3*Ω*s^2=Ω*s^5 := by
  have ht : sevenNormTau γ (s^2) (s^3)=1 := by
    unfold sevenNormTau
    rw [hγ,one_mul,show (s^2)^3=s^6 by ring,show (s^3)^2=s^6 by ring,
      div_self (pow_ne_zero _ hs.ne')]
  refine ⟨ht,?_,?_⟩
  · rw [sevenNormRho,ht,mul_one]
  · ring

/-- The actual second convention (all ten central boxes): x5=a=s³
comes from the clipped-scale endpoint tests, while τ=1 is structural.
The 36 residual equations now give the same original real target. -/
theorem sevenCentralPhysical (c γ Ω s : ℝ) (x : Fin 37 → ℝ)
    (b : Fin 45 → ℝ) (hs : 0<s) (hγ : γ^2=1)
    (hx : x 5=s^3)
    (htop : b 44=1 ∧ b 43=0 ∧ b 42=0 ∧ b 41=1 ∧ b 39=Ω)
    (hg : g7 (x 0) (x 4) (sevenW x (x 5) (Ω*s^5)) (sevenD x) (sevenE x (x 5)) ≠ 0)
    (hk : 0 < x 21)
    (heq : ∀ i : Fin 45, sevenActive i.val →
      sevenY x (x 5) (Ω*s^5) 1 (-c*s^2)
        ⟨i.val,by omega⟩ = sevenNormSlots (s^2) (s^3) b i) :
    Computes (inputs ℝ) 7 (decodeSlots ((X:P)^2+C c) (C γ*X) b) := by
  obtain ⟨ht,hρ,hξ⟩ := sevenCentralScale c γ Ω s hs hγ
  apply sevenNormPhysical (s^2) c γ (s^3) Ω x b
      (pow_ne_zero _ hs.ne') (pow_ne_zero _ hs.ne') htop
  · simpa only [hx,hξ] using hg
  · exact hk
  · intro i hi
    simpa only [hx,ht,hρ,hξ] using heq i hi

#print axioms sevenFirstConePhysical
#print axioms sevenCentralScale
#print axioms sevenCentralPhysical
end
end ChapterSixVolume
