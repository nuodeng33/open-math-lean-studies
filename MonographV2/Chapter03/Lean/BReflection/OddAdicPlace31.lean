module
public import BReflection.OddResidue31
public import BQuarterPoleActual.ValuationConstants
public import BGeneralQuarter.OddPole
@[expose] public section
namespace MultiplicationBudget.BReflection
open IsDedekindDomain.HeightOneSpectrum WithZero
noncomputable section

theorem adic_residue_nonsquare {S L : Type*} [CommRing S] [IsDedekindDomain S]
    [Field L] [Algebra S L] [IsFractionRing S L]
    (w : IsDedekindDomain.HeightOneSpectrum S) (z : ℤ)
    (h : ¬IsSquare (z : w.asIdeal.ResidueField)) :
    ¬IsSquare (z : IsLocalRing.ResidueField (w.valuation L).valuationSubring) := by
  rintro ⟨b,hb⟩
  let e:=MF25.GeneralQuarter.valuationResidueEquiv (L:=L) w
  apply h
  exact ⟨e.symm b,by simpa only [map_intCast,map_mul] using congrArg e.symm hb⟩

def prime31Height : IsDedekindDomain.HeightOneSpectrum ℤ := by
  refine ⟨prime31Ideal,inferInstance,?_⟩
  intro h
  have hmem : (31:ℤ)∈prime31Ideal := by
    change (31:ℤ) ∈ Ideal.span {(31:ℤ)}
    exact Ideal.subset_span (by simp)
  rw [h,Ideal.mem_bot] at hmem
  norm_num at hmem

local instance nfClosureDedekind (L : Type*) [Field L] [CharZero L] [Algebra ℚ L] [FiniteDimensional ℚ L] :
    IsDedekindDomain (integralClosure ℤ L) := integralClosure.isDedekindDomain ℤ ℚ L

local instance nfClosureFraction (L : Type*) [Field L] [CharZero L] [Algebra ℚ L] [FiniteDimensional ℚ L] :
    IsFractionRing (integralClosure ℤ L) L := IsIntegralClosure.isFractionRing_of_finite_extension ℤ ℚ L _

theorem odd_numberfield_valuation31 (L : Type*) [Field L] [CharZero L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (ho : Odd (Module.finrank ℚ L)) :
    ∃ w : IsDedekindDomain.HeightOneSpectrum (integralClosure ℤ L),
      w.asIdeal.LiesOver prime31Ideal ∧
      Odd (w.asIdeal.ramificationIdx ℤ) ∧ Odd (w.asIdeal.inertiaDeg ℤ) ∧
      w.valuation L ((31:L)⁻¹)=exp (w.asIdeal.ramificationIdx ℤ : ℤ) ∧
      ¬IsSquare (3 : IsLocalRing.ResidueField (w.valuation L).valuationSubring) ∧
      ¬IsSquare (6 : IsLocalRing.ResidueField (w.valuation L).valuationSubring) ∧
      ¬IsSquare (-231 : IsLocalRing.ResidueField (w.valuation L).valuationSubring) := by
  let S:=integralClosure ℤ L
  let : Module.IsTorsionFree ℤ S := by
    have : Module.IsTorsionFree ℤ L := by
      rw [Module.isTorsionFree_iff_algebraMap_injective, IsScalarTower.algebraMap_eq ℤ ℚ L]
      exact (algebraMap ℚ L).injective.comp (IsFractionRing.injective ℤ ℚ)
    exact IsIntegralClosure.isTorsionFree ℤ L
  obtain ⟨q,he,hf,h3,h6,h231⟩:=odd_numberfield_place31 L ho
  let w : IsDedekindDomain.HeightOneSpectrum S:=⟨q.val,inferInstance,
    Ideal.ne_bot_of_mem_primesOver prime31Height.ne_bot q.property⟩
  have hw : w.asIdeal.LiesOver prime31Ideal:=q.property.2
  let : w.asIdeal.LiesOver prime31Height.asIdeal:=hw
  have hv : w.valuation L ((31:L)⁻¹)=exp (w.asIdeal.ramificationIdx ℤ : ℤ) := by
    simpa using MF25.GeneralQuarter.adic_inverse_generator (K:=ℚ) (L:=L) prime31Height w (31:ℤ) (by norm_num) rfl
  refine ⟨w,hw,he,hf,hv,?_,?_,?_⟩
  · simpa using adic_residue_nonsquare (L:=L) w 3 (by simpa using h3)
  · simpa using adic_residue_nonsquare (L:=L) w 6 (by simpa using h6)
  · simpa using adic_residue_nonsquare (L:=L) w (-231) (by simpa using h231)
#print axioms adic_residue_nonsquare
#print axioms odd_numberfield_valuation31
end
end MultiplicationBudget.BReflection
