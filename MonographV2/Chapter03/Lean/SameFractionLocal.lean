import Mathlib.RingTheory.DiscreteValuationRing.TFAE
namespace MultiplicationBudget.BReflection.Semilinear
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
set_option linter.style.haveILetI false
variable {R S F:Type} [CommRing R] [CommRing S] [IsDomain R]
  [IsDiscreteValuationRing R] [Field F] [Algebra R F] [IsFractionRing R F]
  [Algebra S F]

/-- A local inclusion of a DVR into another subring of the same fraction
field is surjective; no completion or implicit algebraic extension. -/
theorem local_dvr_same_fraction (f:R→+*S) [IsLocalHom f]
    (hS:Function.Injective (algebraMap S F))
    (hc:∀ r,algebraMap S F (f r)=algebraMap R F r) :
    Function.Surjective f := by
  have hval : IsDiscreteValuationRing R ↔ ValuationRing R :=
    (IsDiscreteValuationRing.TFAE R (IsLocalRing.isField_iff_maximalIdeal_eq.not.mpr (IsDiscreteValuationRing.not_a_field R))).out 1 2
  letI : ValuationRing R := hval.mp inferInstance
  intro s
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (A:=R) (algebraMap S F s)
  have hb' : algebraMap R F b≠0 := map_ne_zero_iff _ (IsFractionRing.injective _ _) |>.2 (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  rcases ValuationRing.dvd_total b a with ⟨c,hc1⟩ | ⟨c,hc1⟩
  · refine ⟨c,hS ?_⟩
    rw [hc,←he,hc1,map_mul,mul_div_cancel_left₀ _ hb']
  · have ha : a≠0:=fun ha=>(mem_nonZeroDivisors_iff_ne_zero.mp hb) (by rw [hc1,ha,zero_mul])
    have ha' : algebraMap R F a≠0 := map_ne_zero_iff _ (IsFractionRing.injective _ _) |>.2 ha
    have hfc : s*f c=1 := by
      apply hS
      rw [map_mul,hc,←he,hc1,map_mul]
      have hc' : algebraMap R F c ≠0 := by
        intro H;apply hb';rw [hc1,map_mul,H,mul_zero]
      rw [map_one]
      rw [div_mul_eq_mul_div,div_self (mul_ne_zero ha' hc')]
    have hu : IsUnit (f c) := IsUnit.of_mul_eq_one s (by rw [mul_comm,hfc])
    obtain ⟨u,hu⟩ := isUnit_of_map_unit f c hu
    refine ⟨↑u⁻¹,?_⟩
    have H : f (u:R)*s=1 := by rw [hu,mul_comm,hfc]
    calc
      _ = f (↑u⁻¹:R)*1 := (mul_one _).symm
      _ = f (↑u⁻¹:R)*(f (u:R)*s) := by rw [H]
      _ = s := by rw [←mul_assoc,←map_mul,Units.inv_mul,map_one,one_mul]
#print axioms local_dvr_same_fraction
end
end MultiplicationBudget.BReflection.Semilinear
