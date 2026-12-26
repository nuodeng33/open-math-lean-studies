module
public import BGeneralQuarter.OddPole
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! Identify the residue field of the original prime with that of
its adic valuation ring inside the fraction field. -/
@[expose] public section
namespace MF25.GeneralQuarter
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 21000

def valuationResidueEquiv {S L : Type*} [CommRing S] [IsDedekindDomain S]
    [Field L] [Algebra S L] [IsFractionRing S L] (w : HeightOneSpectrum S) :
    w.asIdeal.ResidueField ≃+* IsLocalRing.ResidueField (w.valuation L).valuationSubring := by
  rw [←valuationSubringAtPrime_eq_valuationSubring]
  let e := RingEquiv.ofBijective (algebraMap (S ⧸ w.asIdeal) w.asIdeal.ResidueField)
    (Ideal.bijective_algebraMap_quotient_residueField w.asIdeal)
  exact e.symm.trans
    (IsLocalization.AtPrime.equivQuotMaximalIdeal w.asIdeal (valuationSubringAtPrime L w)).toRingEquiv

#print axioms valuationResidueEquiv
end
end MF25.GeneralQuarter
