import FirstNinth
import FirstNinthPK111End
import FirstNinthPK103End
import FirstNinthPK144End
import FirstNinthPK134End
import FirstNinthPK128End
import FirstNinthPK122End

/-! Six direct certificates on the original equations eliminate the ninth chart.
The specialization has odd extension degree; no residue input is assumed. -/
namespace MultiplicationBudget.BReflection.Ninth
open Polynomial IsLocalRing
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000

theorem verified_six : SixInputs :=
  ⟨archived_111, archived_103, archived_144, archived_134, archived_128, archived_122⟩

theorem actual_free_ninth_verified
    {S : Type*} {K : Type} [CommRing S] [IsDedekindDomain S]
    [Algebra ℤ S] [Field K] [CharZero K] [Algebra S K] [IsFractionRing S K]
    (v : IsDedekindDomain.HeightOneSpectrum S) [v.asIdeal.LiesOver prime31Ideal]
    (w : BRowBridge.RowInput K) (ha : w.a=0) (hb : w.b≠0)
    (hr : ∀ j,BRowBridge.rows (X^32) w j=0) : False :=
  actual_free_ninth_of_six verified_six v w ha hb hr

theorem independent_free_ninth_verified
    {σ E : Type} [Field E] [CharZero E] (y : σ → E) (hy : AlgebraicIndependent ℚ y)
    (ho : Odd (Module.finrank ↥(IntermediateField.adjoin ℚ (Set.range y)) E))
    (w : BRowBridge.RowInput E) (ha : w.a=0) (hb : w.b≠0)
    (hr : ∀ j,BRowBridge.rows (X^32) w j=0) : False :=
  independent_free_ninth_of_six verified_six y hy ho w ha hb hr

#print axioms verified_six
#print axioms actual_free_ninth_verified
#print axioms independent_free_ninth_verified
end
end MultiplicationBudget.BReflection.Ninth
