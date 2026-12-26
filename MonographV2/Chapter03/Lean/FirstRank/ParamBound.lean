import FirstRank.ParamDefs

namespace MultiplicationBudget.BReflection.FirstRank
open Matrix
noncomputable section
set_option maxHeartbeats 230000
set_option maxRecDepth 8000


variable {R : Type} [CommRing R]
variable {E : Type} [Field E] [CharZero E]

lemma from_difference (U : Subring R) {x y : R} (h : x-y ∈ U) (hy : y ∈ U) : x ∈ U := by
  have hh := U.add_mem h hy
  rw [sub_add_cancel] at hh
  exact hh

theorem parameters_bounded (V : ValuationSubring E) (z : Point E) (u : E)
    (H : Kernel z) (hm : z.m = 1) (hq : ∀ q : ℚ, algebraMap ℚ E q ∈ V)
    (h : ∀ i, parameters z u i ∈ V) (hA : z.A ∈ V) (hK : z.K ∈ V) (hu : u ∈ V) :
    IntegralPoint V z := by
  have hhalf : (2:E)⁻¹ ∈ V := by
    have hq0 := hq (2:ℚ)⁻¹
    rw [map_inv₀,map_ofNat] at hq0
    exact hq0
  have vA := hA
  have vK := hK
  have vu := hu
  have vB : z.B ∈ V := by
    have h₀ : z.B-(2*u^2) ∈ V := h 0
    have h₁ : 2*u^2 ∈ V := (V.toSubring.mul_mem (ofNat_mem V.toSubring 2) (pow_mem vu 2))
    exact from_difference V.toSubring h₀ h₁
  have vC1 : z.C1 ∈ V := by
    have h₀ : z.C1-(3*u^3) ∈ V := h 1
    have h₁ : 3*u^3 ∈ V := (V.toSubring.mul_mem (ofNat_mem V.toSubring 3) (pow_mem vu 3))
    exact from_difference V.toSubring h₀ h₁
  have vC0 : z.C0 ∈ V := by
    have h₀ : z.C0-(5*u^4) ∈ V := h 2
    have h₁ : 5*u^4 ∈ V := (V.toSubring.mul_mem (ofNat_mem V.toSubring 5) (pow_mem vu 4))
    exact from_difference V.toSubring h₀ h₁
  have vM : z.M ∈ V := by
    have h₀ : z.M-(z.K^2 + 7*u^2) ∈ V := h 3
    have h₁ : z.K^2 + 7*u^2 ∈ V := (V.toSubring.add_mem (pow_mem vK 2) (V.toSubring.mul_mem (ofNat_mem V.toSubring 7) (pow_mem vu 2)))
    exact from_difference V.toSubring h₀ h₁
  have vN : z.N ∈ V := by
    have h₀ : z.N-(z.A^3 + z.K^3 + 11*u^3) ∈ V := h 4
    have h₁ : z.A^3 + z.K^3 + 11*u^3 ∈ V := (V.toSubring.add_mem (V.toSubring.add_mem (pow_mem vA 3) (pow_mem vK 3)) (V.toSubring.mul_mem (ofNat_mem V.toSubring 11) (pow_mem vu 3)))
    exact from_difference V.toSubring h₀ h₁
  have vI : z.I ∈ V := by
    have h₀ : z.I-(13*u^4) ∈ V := h 5
    have h₁ : 13*u^4 ∈ V := (V.toSubring.mul_mem (ofNat_mem V.toSubring 13) (pow_mem vu 4))
    exact from_difference V.toSubring h₀ h₁
  have vJ : z.J ∈ V := by
    have h₀ : z.J-(17*u^5) ∈ V := h 6
    have h₁ : 17*u^5 ∈ V := (V.toSubring.mul_mem (ofNat_mem V.toSubring 17) (pow_mem vu 5))
    exact from_difference V.toSubring h₀ h₁
  have vL : z.L ∈ V := by
    have h₀ : z.L-(z.K^6 + 19*u^6) ∈ V := h 7
    have h₁ : z.K^6 + 19*u^6 ∈ V := (V.toSubring.add_mem (pow_mem vK 6) (V.toSubring.mul_mem (ofNat_mem V.toSubring 19) (pow_mem vu 6)))
    exact from_difference V.toSubring h₀ h₁
  have va : z.a ∈ V := by
    have h₀ : z.a-(z.K^2 + 23*u^2) ∈ V := h 8
    have h₁ : z.K^2 + 23*u^2 ∈ V := (V.toSubring.add_mem (pow_mem vK 2) (V.toSubring.mul_mem (ofNat_mem V.toSubring 23) (pow_mem vu 2)))
    exact from_difference V.toSubring h₀ h₁
  have vp : z.p ∈ V := by
    have h₀ : z.p-(z.A^4 + 29*u^4) ∈ V := h 9
    have h₁ : z.A^4 + 29*u^4 ∈ V := (V.toSubring.add_mem (pow_mem vA 4) (V.toSubring.mul_mem (ofNat_mem V.toSubring 29) (pow_mem vu 4)))
    exact from_difference V.toSubring h₀ h₁
  have vy : z.y ∈ V := by
    have h₀ : z.y-(31*u^2) ∈ V := h 10
    have h₁ : 31*u^2 ∈ V := (V.toSubring.mul_mem (ofNat_mem V.toSubring 31) (pow_mem vu 2))
    exact from_difference V.toSubring h₀ h₁
  have vf : z.f ∈ V := by
    have h₀ : z.f-(37*u^4) ∈ V := h 11
    have h₁ : 37*u^4 ∈ V := (V.toSubring.mul_mem (ofNat_mem V.toSubring 37) (pow_mem vu 4))
    exact from_difference V.toSubring h₀ h₁
  have vo : z.o ∈ V := by
    have h₀ : z.o-(z.A^8 + 41*u^8) ∈ V := h 12
    have h₁ : z.A^8 + 41*u^8 ∈ V := (V.toSubring.add_mem (pow_mem vA 8) (V.toSubring.mul_mem (ofNat_mem V.toSubring 41) (pow_mem vu 8)))
    exact from_difference V.toSubring h₀ h₁
  exact wide_mem V z H hm hhalf hA hK vB vM vC1 vN vC0 vI vp va vJ vL (h 13) (h 14) (h 15) vy vf vo

#print axioms parameters_bounded

end
end MultiplicationBudget.BReflection.FirstRank
