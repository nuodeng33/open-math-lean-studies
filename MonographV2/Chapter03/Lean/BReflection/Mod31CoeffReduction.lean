module
public import BReflection.OddAdicPlace31
public import BReflection.WeightedInitialForm
@[expose] public section
namespace MultiplicationBudget.BReflection
open IsLocalRing IsDedekindDomain.HeightOneSpectrum
noncomputable section

theorem valuation_int_fraction_lift {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation L Γ) (a b : ℤ) (hb : (b : ResidueField V.valuationSubring)≠0) :
    ∃ t : V.valuationSubring, (t:L)=(a:L)/(b:L) ∧
      residue _ t=(a:ResidueField V.valuationSubring)/(b:ResidueField V.valuationSubring) := by
  let R:=V.valuationSubring
  have hU : IsUnit (b:R) := (residue_ne_zero_iff_isUnit (b:R)).mp (by simpa only [map_intCast] using hb)
  let t : R := (a:R)*(↑(hU.unit⁻¹) : R)
  have hmul : t*(b:R)=(a:R) := by
    rw [←hU.unit_spec]
    simp [t,mul_assoc]
  have hbL : (b:L)≠0 := by
    have h := hU.map R.subtype
    exact (by simpa only [map_intCast] using h : IsUnit (b:L)).ne_zero
  have hL := congrArg R.subtype hmul
  simp only [map_mul,map_intCast] at hL
  have hR := congrArg (residue R) hmul
  simp only [map_mul,map_intCast] at hR
  exact ⟨t,(eq_div_iff hbL).mpr hL,(eq_div_iff hb).mpr hR⟩

def mod31ToAdicResidue {S L : Type*} [CommRing S] [IsDedekindDomain S] [Algebra ℤ S]
    [Field L] [Algebra S L] [IsFractionRing S L]
    (w : IsDedekindDomain.HeightOneSpectrum S) [w.asIdeal.LiesOver prime31Ideal] :
    ZMod 31→+*ResidueField (w.valuation L).valuationSubring := by
  let := Localization.AtPrime.algebraOfLiesOver prime31Ideal w.asIdeal
  exact (MF25.GeneralQuarter.valuationResidueEquiv (L:=L) w).toRingHom.comp
    ((algebraMap prime31Ideal.ResidueField w.asIdeal.ResidueField).comp prime31ResidueEquiv.toRingHom)

theorem mod31_int_fraction_reduces {S L : Type*} [CommRing S] [IsDedekindDomain S] [Algebra ℤ S]
    [Field L] [Algebra S L] [IsFractionRing S L]
    (w : IsDedekindDomain.HeightOneSpectrum S) [w.asIdeal.LiesOver prime31Ideal]
    (a b : ℤ) (hb : ¬ ((31:ℤ)∣b)) :
    ∃ t : (w.valuation L).valuationSubring, (t:L)=(a:L)/(b:L) ∧
      residue _ t=mod31ToAdicResidue (L:=L) w ((a:ZMod 31)/(b:ZMod 31)) := by
  let m:=mod31ToAdicResidue (L:=L) w
  have hb31 : (b:ZMod 31)≠0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b 31).not.mpr hb
  have hbR : (b:ResidueField (w.valuation L).valuationSubring)≠0 := by
    intro h
    apply hb31
    exact m.injective (by simpa only [map_intCast,map_zero] using h)
  obtain ⟨t,ht,hr⟩:=valuation_int_fraction_lift (w.valuation L) a b hbR
  refine ⟨t,ht,?_⟩
  rw [hr]
  change _=m ((a:ZMod 31)/(b:ZMod 31))
  simp only [map_div₀,map_intCast]
#print axioms valuation_int_fraction_lift
#print axioms mod31_int_fraction_reduces
end
end MultiplicationBudget.BReflection
