import FirstNinthSix
import FirstRowSpecialize
import BReflection.NinthFirstReduction

namespace MultiplicationBudget.BReflection.Ninth
open Polynomial IsLocalRing
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000

theorem actual_free_ninth_of_six (inputs : SixInputs)
    {S : Type*} {K : Type} [CommRing S] [IsDedekindDomain S]
    [Algebra ℤ S] [Field K] [CharZero K] [Algebra S K] [IsFractionRing S K]
    (v : IsDedekindDomain.HeightOneSpectrum S) [v.asIdeal.LiesOver prime31Ideal]
    (w : BRowBridge.RowInput K) (ha : w.a=0) (hb : w.b≠0)
    (hr : ∀ j,BRowBridge.rows (X^32) w j=0) : False := by
  obtain ⟨p,hp,u⟩ := actual_free_ninth_pending v w ha hb hr
  let : Fact (Irreducible p) := ⟨hp⟩
  let L := AdjoinRoot p
  let : FiniteDimensional K L := (AdjoinRoot.powerBasis hp.ne_zero).finite
  let : IsDedekindDomain (integralClosure S L) := integralClosure.isDedekindDomain S K L
  let : IsFractionRing (integralClosure S L) L := IsIntegralClosure.isFractionRing_of_finite_extension S K L _
  obtain ⟨W,_,_,hc,e,z,_,hcut,hz⟩ := u
  let : CharP (ResidueField (W.valuation L).valuationSubring) 31 := hc
  exact six_last_cases inputs e z hcut hz

theorem independent_free_ninth_of_six (inputs : SixInputs)
    {σ E : Type} [Field E] [CharZero E] (y : σ → E) (hy : AlgebraicIndependent ℚ y)
    (ho : Odd (Module.finrank ↥(IntermediateField.adjoin ℚ (Set.range y)) E))
    (w : BRowBridge.RowInput E) (ha : w.a=0) (hb : w.b≠0)
    (hr : ∀ j,BRowBridge.rows (X^32) w j=0) : False := by
  let zero : Unit → Fin 11 := fun _ => 0
  let guard : Unit → Fin 11 := fun _ => 1
  have hz (i : Unit) : FreeRows.vec w (zero i)=0 := ha
  have hn (i : Unit) : FreeRows.vec w (guard i)≠0 := hb
  obtain ⟨q,hq,hd,x,he,h0,h1⟩ := FreeRows.specialize y hy ho zero guard w hr hz hn
  let : Fact (Irreducible q) := ⟨hq⟩
  let L := AdjoinRoot q
  let : FiniteDimensional ℚ L := .of_finrank_pos hd.pos
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  let domL : IsDedekindDomain (integralClosure ℤ L) := integralClosure.isDedekindDomain ℤ ℚ L
  let fracL : IsFractionRing (integralClosure ℤ L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension ℤ ℚ L _
  obtain ⟨v,hv,_⟩ := odd_numberfield_valuation31 L hd
  exact @actual_free_ninth_of_six inputs (integralClosure ℤ L) L _ domL _ _ _ _ fracL v hv (FreeRows.input x) (h0 ()) (h1 ()) he

#print axioms actual_free_ninth_of_six
#print axioms independent_free_ninth_of_six
end
end MultiplicationBudget.BReflection.Ninth
