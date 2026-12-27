import FirstPoleTiedSubring
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Extend the chosen valuation to an overfield while preserving its residue characteristic. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 8000000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

theorem overfield (V : Valuation K Γ) (L : Type) [Field L] [Algebra K L] :
    ∃ B : ValuationSubring L,V.HasExtension B.valuation := by
  let A := V.valuationSubring
  let f := (algebraMap K L).comp A.subtype
  obtain ⟨B,h,hl⟩ := IsLocalRing.exists_factor_valuationRing f
  let g : A →+* B := f.codRestrict B.toSubring h
  let : IsLocalHom g := hl
  refine ⟨B,Valuation.HasExtension.ofComapInteger ?_⟩
  ext x
  change B.valuation (algebraMap K L x)≤1 ↔ V x≤1
  constructor
  · intro hb
    by_contra hn
    have hx : 1<V x := lt_of_not_ge hn
    have nz := (map_ne_zero V).mp (zero_lt_one.trans hx).ne'
    have e : V x⁻¹<1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx
    let y : A := ⟨x⁻¹,e.le⟩
    have hy : y∈maximalIdeal A := (Valuation.mem_maximalIdeal_iff K V).mpr e
    have hm : algebraMap K L x ∈ B := (B.valuation_le_one_iff _).mp hb
    have unit : IsUnit (g y) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap K L x,hm⟩,?_⟩
      apply B.subtype_injective
      change algebraMap K L x⁻¹*algebraMap K L x=1
      rw [←map_mul,inv_mul_cancel₀ nz,map_one]
    exact (show ¬IsUnit y from hy) (isUnit_of_map_unit g y unit)
  intro hx
  exact B.valuation_le_one (g ⟨x,hx⟩)

theorem preserve31 (V : Valuation K Γ) [CharP (ResidueField V.valuationSubring) 31]
    {L Δ : Type} [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Δ]
    (W : Valuation L Δ) [V.HasExtension W] :
    CharP (ResidueField W.valuationSubring) 31 :=
  charP_of_injective_ringHom (algebraMap (ResidueField V.valuationSubring)
    (ResidueField W.valuationSubring)).injective 31

#print axioms overfield
#print axioms preserve31
end
end MultiplicationBudget.BReflection.Balanced.Blowup
