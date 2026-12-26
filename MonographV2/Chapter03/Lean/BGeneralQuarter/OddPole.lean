module
public import BGeneralQuarter.OddPlace
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification

@[expose] public section
namespace MF25.GeneralQuarter
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 21000

theorem adic_inverse_generator {A B K L : Type*}
    [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.IsTorsionFree A B]
    [Field K] [Field L] [Algebra K L] [Algebra A K] [Algebra A L] [Algebra B L]
    [IsFractionRing A K] [IsFractionRing B L] [IsScalarTower A K L] [IsScalarTower A B L]
    (v : HeightOneSpectrum A) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]
    (a : A) (ha : a≠0) (h : v.asIdeal=Ideal.span {a}) :
    w.valuation L ((algebraMap K L (algebraMap A K a))⁻¹)=
      exp (w.asIdeal.ramificationIdx A : ℤ) := by
  rw [map_inv₀,←valuation_liesOver L v w,v.valuation_of_algebraMap,
    v.intValuation_singleton ha h,←exp_nsmul,←exp_neg,Int.nsmul_eq_mul]
  simp

#print axioms adic_inverse_generator
end
end MF25.GeneralQuarter
