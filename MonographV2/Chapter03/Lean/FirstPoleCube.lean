import SixthPacketCenter
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Remove the choice of cubic root from the sixth-packet entrance.
The shifted constant is kept in its original form. There is no test on u. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open MF25.ReflectionSixthPacket.Chart
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 26000

variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]

def cubes (y : MF25.ReflectionSixthPacket.Chart.Normal E) : MF25.ReflectionSixthPacket.Chart.Normal E :=
  ⟨y.a^3,y.b^3,y.d^3,y.V^3,y.e^3,y.t^3,y.u^3,y.c,y.s^3,y.r^3,y.p^3,y.w^3⟩

def cubicRows (h : E) (x : Raw E) : MF25.ReflectionSixthPacket.Chart.Normal E :=
  let z := x.F⁻¹
  ⟨z*x.a^3,x.b^3/(z^2*x.G^3),z^2*x.d^3,z^7*(x.G^2)^3,(z^2*x.alpha^3)⁻¹,
   z^4*x.t^3,z^4*x.u^3,z^2*x.c-2/27,z^5*x.s^3,z^2*x.r^3/x.G^3,
   z*x.P^3/x.G^3,h^3/(z^2*x.G^3)⟩

theorem cubic_no_root (h Z : E) (x : Raw E) (hz : Z^3*x.F = 1) :
    cubes (normalize h Z x) = cubicRows h x := by
  have eq : Z^3 = x.F⁻¹ := eq_inv_of_mul_eq_one_left hz
  have shift (i : ℕ) : (Z^i)^3 = (x.F⁻¹)^i := by rw [pow_right_comm,eq]
  have c : Z^6 = (x.F⁻¹)^2 := by rw [←eq,←pow_mul]
  ext <;> simp only [cubes,MF25.ReflectionSixthPacket.Chart.normalize,cubicRows,mul_pow,div_pow,inv_pow,shift,c,eq]

variable (ν : Valuation E Γ)

theorem small_cube (x : E) : ν (x^3) < 1 ↔ ν x < 1 := by
  rw [map_pow]
  constructor
  · exact fun h => (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : (3:ℕ) ≠ 0)).mp
      (by rw [one_pow]; exact h)
  exact fun h => pow_lt_one₀ zero_le h (by decide)

theorem center_cubes (Z : E) (y : MF25.ReflectionSixthPacket.Chart.Normal E) :
    center ν (Z^3) (cubes y) ↔ center ν Z y := by
  simp only [center,cubes,small_cube]

theorem packet_test [IsAlgClosed E] (h : E) (x : Raw E) :
    Original (center ν) h x ↔
      x.F ≠ 0 ∧ x.G ≠ 0 ∧ x.alpha ≠ 0 ∧ center ν x.F⁻¹ (cubicRows h x) := by
  constructor
  · rintro ⟨hF,hG,ha,Z,hz,hs⟩
    refine ⟨hF,hG,ha,?_⟩
    have hm := (center_cubes ν Z _).mpr hs
    rw [cubic_no_root h Z x hz, eq_inv_of_mul_eq_one_left hz] at hm
    exact hm
  rintro ⟨hF,hG,ha,hc⟩
  obtain ⟨Z,hz⟩ := IsAlgClosed.exists_pow_nat_eq x.F⁻¹ (by decide : 0 < 3)
  have eq : Z^3*x.F=1 := by rw [hz,inv_mul_cancel₀ hF]
  refine ⟨hF,hG,ha,Z,eq,(center_cubes ν Z _).mp ?_⟩
  rw [cubic_no_root h Z x eq,hz]
  exact hc

#print axioms cubic_no_root
#print axioms packet_test
end
end MultiplicationBudget.BReflection.GeometricMass
