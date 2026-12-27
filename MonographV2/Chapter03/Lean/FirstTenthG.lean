import BReflection.TenthGFirstReduction
import FirstTenth151
import FirstRowSpecialize

/-! Complete the g000 alternative left by the thirty-chart table.
The first result is over the scaling residue field. The number-field and
independent-label consequences return to the original eleven rows. -/
namespace MultiplicationBudget.BReflection.TenthG
open Polynomial IsLocalRing
open MultiplicationBudget.BReflection.Ninth (evalTerms)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000

theorem actual_free_tenthg {S : Type*} {K : Type} [CommRing S] [IsDedekindDomain S]
    [Algebra ℤ S] [Field K] [CharZero K] [Algebra S K] [IsFractionRing S K]
    (v : IsDedekindDomain.HeightOneSpectrum S) [v.asIdeal.LiesOver prime31Ideal]
    (w : BRowBridge.RowInput K) (ha : w.a≠0) (hb : w.b=0) (hf : w.f=0) (hg : w.g≠0)
    (hr : ∀ j,BRowBridge.rows (X^32) w j=0) : False := by
  obtain ⟨p,hp,u⟩ := actual_free_tenthg_pending v w ha hb hf hg hr
  let : Fact (Irreducible p) := ⟨hp⟩
  let L := AdjoinRoot p
  let : FiniteDimensional K L := (AdjoinRoot.powerBasis hp.ne_zero).finite
  let : IsDedekindDomain (integralClosure S L) := integralClosure.isDedekindDomain S K L
  let : IsFractionRing (integralClosure S L) L := IsIntegralClosure.isFractionRing_of_finite_extension S K L _
  obtain ⟨W,_,_,hc,z,hcut,hz⟩ := u
  let : CharP (ResidueField (W.valuation L).valuationSubring) 31 := hc
  exact g000_exclusion z hcut hz

theorem independent_free_tenthg {σ E : Type} [Field E] [CharZero E]
    (y : σ → E) (hy : AlgebraicIndependent ℚ y)
    (ho : Odd (Module.finrank ↥(IntermediateField.adjoin ℚ (Set.range y)) E))
    (w : BRowBridge.RowInput E) (ha : w.a≠0) (hb : w.b=0) (hf : w.f=0) (hg : w.g≠0)
    (hr : ∀ j,BRowBridge.rows (X^32) w j=0) : False := by
  let zero : Fin 2 → Fin 11 := ![1,3]
  let guard : Fin 2 → Fin 11 := ![0,4]
  have hz (i : Fin 2) : FreeRows.vec w (zero i)=0 := by
    fin_cases i
    · exact hb
    · exact hf
  have hn (i : Fin 2) : FreeRows.vec w (guard i)≠0 := by
    fin_cases i
    · exact ha
    · exact hg
  obtain ⟨q,hq,hd,x,he,h0,h1⟩ := FreeRows.specialize y hy ho zero guard w hr hz hn
  let : Fact (Irreducible q) := ⟨hq⟩
  let L := AdjoinRoot q
  let : FiniteDimensional ℚ L := .of_finrank_pos hd.pos
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  let domL : IsDedekindDomain (integralClosure ℤ L) := integralClosure.isDedekindDomain ℤ ℚ L
  let fracL : IsFractionRing (integralClosure ℤ L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension ℤ ℚ L _
  obtain ⟨v,hv,_⟩ := odd_numberfield_valuation31 L hd
  exact @actual_free_tenthg (integralClosure ℤ L) L _ domL _ _ _ _ fracL v hv (FreeRows.input x) (h1 0) (h0 0) (h0 1) (h1 1) he

#print axioms actual_free_tenthg
#print axioms independent_free_tenthg
end
end MultiplicationBudget.BReflection.TenthG
